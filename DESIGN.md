# htt 设计规范（Design Document）

> 状态：语言规范与核心架构封版（2026-10-26 ~ 后续 grilling 收尾）  
> 目标实现：Haskell / Stack

---

## 1. 定位与总体工作流

`htt` 是一个轻量级类 Ott 语法解析与模板替换工具：

- **输入 1**：一份 `.syntax` 规则文件，定义文法（entity / family / derive）及各输出目标（默认 `tex`）的渲染模板。
- **输入 2**：任意目标文件（或 stdin），其中嵌入了待替换的语法片段区域（`[[ ... ]]` 或 `[=[ ... ]=]`）。
- **输出**：将目标文件中的每个嵌入区域解析并替换为目标渲染文本，其余正文原样透传。

```text
rules.syntax ──► Parser ──► Elaborator (去糖 / where 提升 / 静态检查) ──► CoreGrammar
                                                                             │
target file  ──► Region Scanner ([=[...]=]) ──► Earley + 一阶合一 + SPPF ────┴──► Renderer ──► output
```

核心设计原则：
1. **可读性优先**：隐式终结符、空白敏感产生式、零冗余关键字。
2. **输出等价而非树等价**：作为纯替换工具，沿用 Ott 式歧义判定——只关心最终渲染文本是否唯一。
3. **无人工深度上限的多态**：拒绝预展开 CFG，直接用 Earley + 一阶合一表达无界嵌套 family 与相等约束。

---

## 2. `.syntax` 规则语言规范

### 2.1 词法、注释与字面逃生舱

- **标识符与词边界**：标识符字符按 Unicode XID 判定；词型终结符（首尾为 XID 字符）带词边界检查（例如 `if` 不匹配 `ifx`）。大小写无语义（Unicode 标识符无统一大小写概念），family 与能力名在定义、声明、使用处写法完全一致。
- **注释**：
  - 行注释：`--` 按类 Haskell 规则，仅在**前非符号字符且后跟空白或行尾**时开启行注释。因此 `-->`、`<--`、`--|` 等箭头/运算符均为普通字面符号。
  - 块注释：`{- ... -}`（支持嵌套）。
  - 注释仅存在于 `.syntax` 文件中，目标文件区域内不自动跳过注释。
- **Pragma 保留位**：移除早期 `SUGAR` / `MIXFIX` pragma，仅保留 `{-# ... #-}` 词法位供将来使用。
- **产生式内字面量逃生舱**：
  - 使用双引号 `"..."` 显式声明字面终结符（内部仅支持 `\"` 与 `\\` 两种转义），例如 `"|"`, `"--"`, `"@"`, `"?"`, `"type"`, `"foo"`。
  - 引号内一律视为字面终结符，不触发注释、元字符、nonterminal 引用或 family 调用，并保持规则的相邻空白语义（`"|"e"|"` 严格相邻，`"|" e "|"` 允许中间空白）。
  - **不使用反斜杠 `\` 作为产生式通用转义符**，以保护 PL 语法中高频的裸反斜杠（如 `\x. e`、`/\`、`\/`）。

### 2.2 顶层声明

#### 1. 普通 Entity（非终结符与别名）

```text
expr {{ tex e }}, value {{ tex v }} ::=
| ( expr )
| expr1@expr + expr2@expr {{ tex [[expr1]] + [[expr2]] }}
deriving (eqn)

prop ::=
| eqn(?X)
| prop1@prop /\ prop2@prop {{ tex [[prop1]] \land [[prop2]] }}
```

- 同一 LHS 上逗号分隔的多个名字定义**同一个 entity**；在任意产生式 RHS 中引用任一别名都指向该 entity。
- **原子产生式范围**：
  - 仅**带有至少一个 `{{ <target> ... }}` 注解的 LHS 别名**自动生成对应的原子产生式（可在目标中直接匹配该别名文本并渲染）。
  - 不带任何模板注解的 LHS（如 `prop ::= ...`）仅为普通非终结符，不自动把自身名字当作可匹配的字面元变量。
  - 别名是否生成原子产生式按别名独立判定（`expr {{ tex e }}, value ::= ...` 中仅 `expr` 为原子产生式）。
  - 是否属于原子产生式不随当前 CLI `-t <target>` 改变；若目标 `t` 未显式提供模板，则回退输出原样别名文本。
- **纯原子元变量简写**：无复合产生式的纯元变量 entity 可省略 `::=`，直接声明：
  ```text
  i {{ tex i }}, j {{ tex j }}
  x {{ tex x }} deriving (eqn)
  ```
  等价于空产生式列表的普通 entity。

#### 2. 全称 Grammar Family（n 元构造子）

```text
grammar list(X) ::=
| [ ]
| [ xs@items ]
where
  items ::= x@X | x@X , xs@items
deriving (eq if X derives eq)

grammar pair(X, Y) ::=
| ( x@X , y@Y )
deriving (eq if X derives eq and Y derives eq)
```

- `grammar F(X1, ..., Xn)` 为 n 元全称构造子（$n \ge 1$），可任意嵌套（如 `list(list(expr))`）。
- 参数可带能力约束：`(X derives eq)`。
- 能力传播由构造子显式声明，条件支持合取：`deriving (c if X derives c1 and Y derives c2)`。
- `grammar` family 名称本身**永不是**原子产生式。

#### 3. Opt-in Derive Family（单参数能力）

```text
derive eqn(X) ::=
| lhs@X = rhs@X {{ tex [[lhs]] = [[rhs]] }}
```

- `derive C(X)` 仅对显式声明 `deriving (C)`（或经构造子传播满足 `X derives C`）的 grammar 表达式有效。
- 当前限制为**单参数**（多参数关系先用普通非终结符表达；未来按需扩展顶层 standalone `deriving j(expr, type)`，并将 `deriving (eqn)` 视为其语法糖）。
- `deriving (...)` 仅用于声明；`X derives c` 仅用于参数或传播条件。
- `derive` family 名称本身**永不是**原子产生式。

#### 4. `where` 局部辅助规则

- 任何 family 均可附带 `where` 块定义局部辅助非终结符（如 `list(X)` 中的 `items`）。
- 局部规则自动闭包外层 family 的所有类型参数与约束，对外不可见，不参与顶层入口匹配，也不会污染全局裸词命名空间。
- 静态 elaboration 阶段经 **lambda lifting** 编译为隐藏 family（例如 `list/items(X)`）。

### 2.3 产生式规则、隐式终结符与空白语义

- **隐式终结符**：
  - 裸词若在展开后的文法中声明为 nonterminal（或当前可见的 family 参数 / `where` 辅助规则），则解析为引用；否则为字面终结符。
  - 标点符号自动为字面终结符。
  - `foo(x)` 若 `foo` 已声明为 family 则解析为 family 应用，否则按字面终结符序列解析。
- **空白敏感**：
  - 产生式 RHS 中相邻两元素之间**无空白** → 目标输入中必须严格相邻。
  - 产生式 RHS 中相邻两元素之间**有空白** → 目标输入中匹配 `[ \t\r\n]*`（允许零个或多个空白）。
- **允许左递归，不做优先级与结合性声明**（由括号产生式与 Ott 式歧义规则处理）。
- **多态占位符 `?X`**：
  - `?X` 可出现在产生式 RHS 的 family 参数位（如 `eqn(?X)`、`pair(?X, ?X)`），可绑定任意合法 grammar 表达式，无嵌套深度限制。
  - 同一产生式内同名 `?X` 必须相等（一阶合一约束）。
  - `?X` 仅存在于文法层，模板中不可引用。

### 2.4 引用 Binder 与多目标模板

- **Binder**：`name@sym` 为产生式元素绑定模板变量名；不提供位置引用 `$n`。
  - 同一产生式中**唯一出现**的裸非终结符或形参可直接用其名字引用（如 `[[expr]]`、`[[X]]`）。
  - 重复出现的非终结符，以及带参数的 family / 多态应用（如 `xs@list(expr)`、`e@eqn(?X)`）必须显式命名 binder。
- **模板语法**：`{{ <target> ... }}`（同一产生式或别名可附带多个 target，如 `{{ tex ... }} {{ typst ... }}`）。
  - 模板是纯文本 + `[[name]]` 插值，不做宏展开或表达式求值。
  - 扫描规则：**遇首个 `}}` 直接关闭**，不做花括号计数也不设额外避让；模板内容自动 trim 首尾空白（例如 `{{ tex e }}` 渲染为 `e`）。TeX 模板中若嵌套花括号紧邻产生 `}}`（如 `\frac{a}{\mathsf{[[e2]]}}`），由用户加空格写成 `\frac{a}{\mathsf{[[e2]]} }` 避开。
  - **缺省模板**：产生式未给当前 `<target>` 提供模板时，由产生式文本自动合成（`x@X` 合成为 `[[x]]`，引号字面量去引号，保留产生式原文空白）。

### 2.5 元变量自动后缀与开放词法

- **仅对原子元变量生效**（例如 `expr {{ tex e }}`、`i {{ tex i }}`），按词边界整体识别后缀：
  - 数字后缀：`expr1` $\mapsto$ `e_{1}`、`expr12` $\mapsto$ `e_{12}`
  - 撇号后缀：`expr'` $\mapsto$ `e'`、`expr''` $\mapsto$ `e''`
  - **受限下划线下标**：`expr_idx` $\mapsto$ `e_{<idx渲染>}`，其中 `idx` **仅允许数字或已声明的原子元变量**（支持递归后缀，如 `expr_i1` $\mapsto$ `e_{i_{1}}`），防止误吞 `var_init` 等普通下划线词。
  - 支持撇号与下标组合（如 `expr1'`、`expr'_1`、`expr_i'` $\mapsto$ `e'_{1}` / `e'_{i}`）。
  - 若某完整词已被显式声明为独立非终结符/元变量，显式声明优先。
- **暂不引入正则或内置开放词法类**（`ident`/`nat` 等），沿用 Ott 纯元变量 + 字面终结符路线；解析器底层扫描接口保持抽象，留出未来按需扩展空间。

---

## 3. 目标文件扫描、入口语义与 CLI

### 3.1 区域定界符（Lua 风格）

目标文件中支持 Lua 风格可变长度定界符：

```text
[===...===[  ...region content...  ]===...===]
  (k 个 '=')                         (k 个 '=')
```

- $k = 0$ 即常规 `[[ ... ]]`，遇首个 `]]` 关闭（列表类规则含空格时日常也可写 `[[ [x, [y] ] ]]`）。
- $k \ge 1$ 如 `[=[ ... ]=]`、`[==[ ... ]==]`，用于内部含不可加空格避开的 `]]` 场景（对象语言指称语义 `[[ e ]]`、严格无空格嵌套列表、半开区间 `[a, b)` 等）。
- 区域内部**零转义、所见即所得**；进入解析前自动 trim 区域首尾空白。

### 3.2 顶层入口与歧义策略

对每个扫描到的区域（trim 首尾空白后）：
1. **无 start symbol**；按 `.syntax` 中的**顶层声明顺序**依次尝试每个顶层声明（普通 entity、`grammar` family、`derive` family；`where` 隐藏规则不参与）。
   - 普通 entity 以 `E` 尝试；
   - n 元 family 以 `F(?X1, ..., ?Xn)`（携带声明处参数约束）尝试。
2. 取**第一个能够完整匹配整个区域**的顶层声明。声明顺序本身是语言语义的一部分。
3. 在该声明内执行 **Ott 式输出等价歧义判定**：
   - `0` 个完整 parse → 该声明不匹配，继续尝试下一个顶层声明（全部失败则报 `no match`）；
   - `≥ 1` 个完整 parse，且所有 parse 渲染得到的**最终字符串完全相同** → 成功，输出该字符串；
   - 渲染得到 **`> 1` 种不同字符串** → 报 `ambiguity` 错误（不再尝试后续顶层声明）。

### 3.3 错误处理与 CLI

- **严格失败策略**：扫描并解析目标文件中的**全部**区域，收集所有错误（`no match`、`ambiguity` 及未闭合定界符），经 `diagnose` 输出带源码行号、下划线与多 Marker（如重复声明/歧义候选）的富诊断到 `stderr`（TTY 自动彩色，管道/重定向自动降级为无 ANSI 纯文本），以非零退出码退出，**不写入半成品输出文件**。
- **CLI 形态**（标准 Unix filter）：
  ```text
  htt <rules.syntax> [input] [-o output] [-t target]
  htt -h | --help
  htt -V | --version
  ```
  - `rules.syntax`：单个规则文件（暂不支持多文件合并）。
  - `input`：省略时读取 `stdin`。
  - `-o output`：省略时写入 `stdout`。
  - `-t target`：选择渲染目标，默认 `tex`。
  - `-h` / `--help`、`-V` / `--version`：输出帮助或版本号后正常退出。

---

## 4. 核心解析引擎设计

### 4.1 为什么用 Earley + 一阶合一

允许 `?X` 无界嵌套 + 产生式内同名 `?X` 相等约束时，语言不再是上下文无关语言（与 $\{[^n a ]^n = [^n a ]^n\}$ 求交可证非 CFL）。因此预展开有限 CFG 必然引入人工嵌套深度上限；放弃相等约束（`Any_C` 近似）会在同名 token 于不同类别渲染不同时制造假歧义。

故采用 **Earley + 一阶合一（Pereira & Warren 1983, *Parsing as Deduction*）**。

### 4.2 一阶文法项与能力约束传播

```haskell
type Name   = Text
type MetaId = Int

-- 自由单子统一运行期合一项（GExpr）与编译期模板参数项（Term）
data GTerm a
  = GVar !a
  | GCon Name [GTerm a]   -- 0 元 entity 为 GCon name []；family 为 GCon f args
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

type GExpr   = GTerm MetaId
type Term    = GTerm Int
type Subst   = IntMap GExpr
type Constrs = IntMap (Set Name)   -- 每个 MetaId 需满足的 derive 能力集合

-- 对应 `expr deriving (eq)` 及 `grammar pair(X,Y) deriving (eq if X derives eq and Y derives eq)`
data DeriveRule = DeriveRule
  { drCap    :: Name
  , drHead   :: (Name, Int)           -- (构造子名, arity)
  , drPrems  :: [(Int, Name)]         -- 第 i 个参数须满足某能力
  }
```

合一与约束检查规则：
- `GVar v` 与 `GVar u` 合一：绑定后合并二者的能力约束集合。
- `GVar v`（携带约束集合 `Cs`）绑定到 `GCon f args`：对每个 `c ∈ Cs`，查找 `(c, f, length args)` 对应的 `DeriveRule`；
  - 不存在 → 合一失败（回溯/剪枝该项）；
  - 存在 → 递归把 `drPrems` 中的能力约束施加到对应的 `args`（若实参已是 `GCon` 则继续查表，若是 `GVar` 则并入该变量的约束集）。
- 发生出现检查（occurs check）失败 → 合一失败。

### 4.3 终止性与 Vacuous Parse 过滤

1. **编译期静态检查**：检查规则依赖图中是否存在递增参数的 family 递归（例如 `w(X) ::= w(list(X))`），发现即拒绝编译。
2. **运行期 0-span 过滤**：同一位置 `j` 上不消耗输入的 `Predict` 链中，禁止同一构造子出现更深嵌套（同一 span 上不消耗输入的 family 嵌套只保留一层）。
3. **SPPF 自环跳过**：在构建与遍历解析森林时忽略同 `(head, start, end)` 的空推导自环（Ott 式 vacuous parse 过滤）。

### 4.4 两阶段 Scannerless Earley SPPF 与短路渲染

产生式 RHS 编译为元素序列：

```haskell
data RhsElem
  = REOptSpace                 -- 规则中相邻元素间有空白 -> [ \t\r\n]*
  | RELitWord Text             -- 词型字面终结符（首尾检查非 XID 边界）
  | RELitSym Text              -- 非词型符号字面终结符（精确匹配）
  | REMetavar Name Text Text   -- 原子元变量（binder, alias, base 渲染；支持数字/'/受限 _idx 后缀）
  | RENonTerm Name Term        -- 非终结符 / family 引用（binder 名, 产生式文法项）
```

Earley 运行分为两阶段（Scott 2008）：
- **Phase 1（建有限 SPPF）**：
  - Chart Item 不携带任何渲染文本，入表前按变量出现顺序 α-规范化为 `ItemKey` 映射到唯一 `NodeId`，所有推导记录为入边 `Edge`；
  - `Complete` 时先检查头部匹配再对子项做 α-freshening，与父项槽位做一阶合一 + 能力约束传播；
  - 输入文本经 `T.tails` 零拷贝预索引为 `InputView`，避免 UTF-8 `Text` 上的重复线性扫描。
- **Phase 2（截断半环记忆化渲染）**：
  - 输出域使用截断半环 `OutSet = OutZero | OutOne !Text | OutAmbig !Text !Text`；
  - 遍历 SPPF 时维护 `visiting` 栈切断空推导环（仅当求值未触发环截断时写入记忆化缓存），一旦在节点或顶层聚合到 2 种不同字符串即短路返回歧义错误。

---

## 5. Haskell 模块划分

核心依赖：`base`, `text`, `containers`, `transformers`, `megaparsec`, `diagnose`, `prettyprinter`。

| 模块 | 职责 |
|---|---|
| `Htt.Syntax.AST` | 表层 AST（附 `Span`/`Located`/`SurfaceTemplate`）、`CoreGrammar`、`GTerm a`、`RhsElem`、`Template`、`DeriveRule` |
| `Htt.Syntax.Parser` | `megaparsec` 解析 `.syntax`（注释剥离、空白敏感 RHS、双引号字面量、`{{ target ... }}`、`O(1)` 偏移采集与 `diagnose` 语法报错） |
| `Htt.Syntax.Elaborate` | 别名归并、原子元变量预排序、`where` lambda lifting、裸词消歧、binder 与缺省模板合成、全量静态检查与多 Marker `ElabError` |
| `Htt.Engine.Unify` | 一阶合一（含 occurs check）与能力约束传播 |
| `Htt.Engine.Earley` | 两阶段 Scannerless Earley SPPF、`InputView` 索引、Unicode 词边界、元变量后缀扫描、0-span 过滤、`OutSet` 截断半环短路渲染 |
| `Htt.Filter` & `app/Main.hs` | Lua 风格 `[=[...]=]` 扫描、顶层声明按序尝试、行表延迟偏移转行列、`diagnose` 渲染与 `htt` CLI（含 `-h`/`--help`、`-V`/`--version`） |

---

## 6. 明确的非目标与后续可扩展点

以下特性当前**明确不做**（按需再加，不在初版引入复杂度）：

- 运算符优先级 / 结合性声明（`infixl` / `infixr`）与 `SUGAR` / `MIXFIX` pragma；
- 用户自定义正则或内置开放词法类（`ident` / `nat`）；
- 多参数 `derive` / standalone `deriving j(expr, type)`；
- 多个 `.syntax` 文件合并或 `import`；
- 目标正文外层对裸 `[[` 的逃逸语法；
- 非 `tex` target 下的自定义元变量后缀格式化（初版统一沿用 TeX 风格 `base' _{sub}`，待实际接入第二个 target 时再扩展）；
- 宽容模式 CLI flag（如 `--keep-on-error`）。
