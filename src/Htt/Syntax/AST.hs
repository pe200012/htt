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
    -- * Surface syntax
  , SurfaceFile(..)
  , TopDecl(..)
  , EntityDecl(..)
  , AliasDecl(..)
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

-- Surface syntax ------------------------------------------------------------

newtype SurfaceFile = SurfaceFile [ TopDecl ]
  deriving ( Eq, Show )

data TopDecl = TdEntity EntityDecl | TdFamily FamilyDecl
  deriving ( Eq, Show )

data EntityDecl
  = EntityDecl
  { edAliases :: [ AliasDecl ], edProds :: [ ProdDecl ], edDeriving :: [ DeriveCond ] }
  deriving ( Eq, Show )

data AliasDecl = AliasDecl { adName :: Name, adTemplates :: [ ( Target, Template ) ] }
  deriving ( Eq, Show )

data FamilyDecl
  = FamilyDecl { fdKind     :: FamilyKind
               , fdName     :: Name
               , fdParams   :: [ ParamDecl ]
               , fdProds    :: [ ProdDecl ]
               , fdWhere    :: [ LocalRule ]
               , fdDeriving :: [ DeriveCond ]
               }
  deriving ( Eq, Show )

data ParamDecl = ParamDecl { pdName :: Name, pdCaps :: [ Name ] }
  deriving ( Eq, Show )

data LocalRule = LocalRule { lrName :: Name, lrProds :: [ ProdDecl ] }
  deriving ( Eq, Show )

data DeriveCond = DeriveCond { dcCap :: Name, dcPrems :: [ ( Name, Name ) ] }
  deriving ( Eq, Show )

data ProdDecl = ProdDecl { pdRhs :: [ RhsTok ], pdTemplates :: [ ( Target, Template ) ] }
  deriving ( Eq, Show )

data RhsTok = RhsTok { rtSpace :: Bool, rtKind :: RhsTokKind }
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
