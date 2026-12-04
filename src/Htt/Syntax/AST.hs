{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Surface syntax trees and the elaborated core grammar.
module Htt.Syntax.AST
  ( -- * Basic names
    Name
  , Target
  , MetaId
    -- * Grammar terms and unification structures
  , GTerm(..)
  , GExpr
  , Term
  , Subst
  , Constrs
  , DeriveRule(..)
  , DeriveTable
    -- * Core grammar
  , CoreGrammar(..)
  , CoreEntity(..)
  , CoreFamily(..)
  , FamilyKind(..)
  , CoreProd(..)
  , RhsElem(..)
  , Template(..)
  , TemplatePiece(..)
  , TopEntry(..)
    -- * Source locations
  , Span(..)
  , Located(..)
    -- * Surface syntax
  , SurfaceFile(..)
  , TopDecl(..)
  , EntityDecl(..)
  , AliasDecl(..)
  , SurfaceTemplate(..)
  , FamilyDecl(..)
  , ParamDecl(..)
  , LocalRule(..)
  , DeriveCond(..)
  , ProdDecl(..)
  , RhsTok(..)
  , RhsTokKind(..)
    -- * Lexical character classes
  , isIdentStart
  , isIdentCont
  , isSymbolChar
  , isWordText
  ) where

import           Control.Monad      ( ap )

import           Data.Char          ( GeneralCategory(..)
                                    , generalCategory
                                    , isAlpha
                                    , isAlphaNum
                                    , isMark
                                    )
import           Data.IntMap.Strict ( IntMap )
import           Data.Map.Strict    ( Map )
import           Data.Set           ( Set )
import           Data.Text          ( Text )
import qualified Data.Text          as T

type Name = Text

type Target = Text

type MetaId = Int

-- | Free monad over a variable type.  A nullary constructor is an entity; a
-- constructor with arguments is a family application.
data GTerm a = GVar !a | GCon Name [ GTerm a ]
  deriving ( Eq, Ord, Show, Functor, Foldable, Traversable )

instance Applicative GTerm where
  pure = GVar

  (<*>) = ap

instance Monad GTerm where
  GVar a >>= f = f a
  GCon headName args >>= f = GCon headName (map (>>= f) args)

-- | Grammar expressions use unification metavariables.
type GExpr = GTerm MetaId

-- | Production terms use template-variable indices: @[0 .. arity-1]@ are
-- family parameters, higher indices are production-local @?X@ metavariables.
type Term = GTerm Int

type Subst = IntMap GExpr

-- | Capability requirements attached to unification variables.
type Constrs = IntMap (Set Name)

-- | @DeriveRule cap (head, arity) premises@: a term @head args@ derives
-- @cap@ when every @(i, c)@ in @premises@ has @args !! i deriving c@.
data DeriveRule
  = DeriveRule { drCap :: Name, drHead :: ( Name, Int ), drPrems :: [ ( Int, Name ) ] }
  deriving ( Eq, Ord, Show )

-- | Key is @(capability, head, arity)@.
type DeriveTable = Map ( Name, Name, Int ) [ ( Int, Name ) ]

data RhsElem
  = REOptSpace
  | RELitWord Text
  | RELitSym Text
  | REMetavar Name Text Text
  | RENonTerm Name Term
  deriving ( Eq, Ord, Show )

data TemplatePiece = TpLit Text | TpRef Name
  deriving ( Eq, Ord, Show )

newtype Template = Template [ TemplatePiece ]
  deriving ( Eq, Ord, Show )

data CoreProd
  = CoreProd { cpHead      :: Name
             , cpArity     :: Int
             , cpMetaCount :: Int
             , cpRhs       :: [ RhsElem ]
             , cpTemplate  :: Template
             }
  deriving ( Eq, Ord, Show )

data CoreEntity = CoreEntity { ceId :: Int, ceName :: Name, ceProds :: [ Int ] }
  deriving ( Eq, Ord, Show )

data FamilyKind = FamilyGrammar | FamilyDerive
  deriving ( Eq, Ord, Show )

data CoreFamily
  = CoreFamily { cfName      :: Name
               , cfArity     :: Int
               , cfKind      :: FamilyKind
               , cfParamCaps :: [ [ Name ] ]
               , cfProds     :: [ Int ]
               }
  deriving ( Eq, Ord, Show )

data TopEntry = TopEntity Name | TopFamily Name
  deriving ( Eq, Ord, Show )

data CoreGrammar
  = CoreGrammar
  { cgProds           :: IntMap CoreProd
  , cgProdsByHead     :: Map Name [ Int ]
  , cgEntities        :: IntMap CoreEntity
  , cgEntityByName    :: Map Name Int
  , cgFamilies        :: Map Name CoreFamily
  , cgVisibleFamilies :: Set Name
  , cgVisibleEntities :: [ Name ]
  , cgDeriveTable     :: DeriveTable
  , cgCapabilities    :: Set Name
  , cgTopEntries      :: [ TopEntry ]
  , cgDeclaredNames   :: Set Name
  , cgAtomicAliases   :: [ ( Text, Text ) ]
  }
  deriving ( Show )

-- Source locations ----------------------------------------------------------

-- | Half-open character offset range @[spStart, spEnd)@ in the normalized
-- @.syntax@ source (@\\r\\n@ normalized to @\\n@).
data Span = Span !Int !Int | NoSpan
  deriving ( Eq, Ord, Show )

instance Semigroup Span where
  NoSpan <> s = s
  s <> NoSpan = s
  Span s1 e1 <> Span s2 e2 = Span (min s1 s2) (max e1 e2)

instance Monoid Span where
  mempty = NoSpan

-- | A surface syntax element paired with its source span.  'Eq' and 'Ord'
-- ignore the span so structural equality is unaffected by layout edits.
data Located a = L { locSpan :: !Span, locVal :: a }
  deriving ( Show, Functor, Foldable, Traversable )

instance Eq a => Eq (Located a) where
  L _ a == L _ b = a == b

instance Ord a => Ord (Located a) where
  compare (L _ a) (L _ b) = compare a b

-- Surface syntax ------------------------------------------------------------

newtype SurfaceFile = SurfaceFile [ TopDecl ]
  deriving ( Eq, Show )

data TopDecl = TdEntity EntityDecl | TdFamily FamilyDecl
  deriving ( Eq, Show )

data EntityDecl
  = EntityDecl { edSpan     :: !Span
               , edAliases  :: [ AliasDecl ]
               , edProds    :: [ ProdDecl ]
               , edDeriving :: [ DeriveCond ]
               }
  deriving ( Eq, Show )

data SurfaceTemplate
  = SurfaceTemplate
  { stSpan :: !Span, stTarget :: Target, stBody :: Template, stRefs :: [ Located Name ] }
  deriving ( Eq, Show )

data AliasDecl = AliasDecl { adName :: Located Name, adTemplates :: [ SurfaceTemplate ] }
  deriving ( Eq, Show )

data FamilyDecl
  = FamilyDecl
  { fdSpan       :: !Span
  , fdKind       :: FamilyKind
  , fdName       :: Located Name
  , fdParamsSpan :: !Span
  , fdParams     :: [ ParamDecl ]
  , fdProds      :: [ ProdDecl ]
  , fdWhere      :: [ LocalRule ]
  , fdDeriving   :: [ DeriveCond ]
  }
  deriving ( Eq, Show )

data ParamDecl = ParamDecl { pdName :: Located Name, pdCaps :: [ Located Name ] }
  deriving ( Eq, Show )

data LocalRule = LocalRule { lrName :: Located Name, lrProds :: [ ProdDecl ] }
  deriving ( Eq, Show )

data DeriveCond
  = DeriveCond
  { dcSpan :: !Span, dcCap :: Located Name, dcPrems :: [ ( Located Name, Located Name ) ] }
  deriving ( Eq, Show )

data ProdDecl
  = ProdDecl { pdSpan :: !Span, pdRhs :: [ RhsTok ], pdTemplates :: [ SurfaceTemplate ] }
  deriving ( Eq, Show )

data RhsTok = RhsTok { rtSpan :: !Span, rtSpace :: Bool, rtKind :: RhsTokKind }
  deriving ( Eq, Show )

data RhsTokKind = RkWord Name | RkSym Text | RkQuoted Text | RkMeta Name
  deriving ( Eq, Show )

-- Character classes ---------------------------------------------------------

-- | Approximation of Unicode XID_Start: letters (including letter numbers)
-- and the ASCII underscore are not starts, so this is /not/ a continuation
-- character.
isIdentStart :: Char -> Bool
isIdentStart c = isAlpha c || generalCategory c == LetterNumber

-- | Approximation of Unicode XID_Continue.
isIdentCont :: Char -> Bool
isIdentCont c
  = isAlphaNum c
  || isMark c
  || c == '_'
  || generalCategory c == LetterNumber
  || generalCategory c == OtherLetter

-- | Haskell-style operator characters.  Used only for deciding whether a
-- @--@ may start a line comment.
isSymbolChar :: Char -> Bool
isSymbolChar c = c `elem` ("!#$%&*+./<=>?@\\^|-~:" :: String)

-- | A literal that should be matched with word boundaries.
isWordText :: Text -> Bool
isWordText t = case ( T.uncons t, T.unsnoc t ) of
  ( Just ( c, _ ), Just ( _, d ) ) -> isIdentStart c && isIdentCont d
  _ -> False
