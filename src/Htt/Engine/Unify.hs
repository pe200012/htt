-- | First-order unification with capability-constraint propagation.
module Htt.Engine.Unify ( resolve, unifyTerms, requireCap, mergeContext ) where

import           Control.Monad      ( foldM )

import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict    as Map
import qualified Data.Set           as Set

import           Htt.Syntax.AST

-- | Follow the substitution to the representative term.
resolve :: Subst -> GExpr -> GExpr
resolve subst expr = case expr of
  GVar v  -> case IntMap.lookup v subst of
    Nothing    -> expr
    Just bound -> resolve subst bound
  GCon {} -> expr

occurs :: Subst -> MetaId -> GExpr -> Bool
occurs subst var = any (\v -> case IntMap.lookup v subst of
                          Nothing    -> v == var
                          Just bound -> occurs subst var bound)

-- | Add @cap@ as a requirement on @expr@.  A concrete constructor must have a
-- matching derive rule; a variable simply accumulates the requirement.
requireCap :: DeriveTable -> GExpr -> Name -> Subst -> Constrs -> Maybe ( Subst, Constrs )
requireCap table expr cap subst constrs = case resolve subst expr of
  GVar v -> Just ( subst, IntMap.insertWith Set.union v (Set.singleton cap) constrs )
  GCon headName args -> case Map.lookup ( cap, headName, length args ) table of
    Nothing       -> Nothing
    Just premises -> foldM (\( subst', constrs' ) ( index, premiseCap ) -> case drop index args of
                              (arg : _) -> requireCap table arg premiseCap subst' constrs'
                              []        -> Nothing) ( subst, constrs ) premises

bindVar :: DeriveTable -> MetaId -> GExpr -> Subst -> Constrs -> Maybe ( Subst, Constrs )
bindVar table var rawTerm subst constrs
  | term == GVar var = Just ( subst, constrs )
  | occurs subst var term = Nothing
  | otherwise
    = let
        requirements = IntMap.findWithDefault Set.empty var constrs
        subst'       = IntMap.insert var term subst
        constrs'     = IntMap.delete var constrs
      in 
        foldM
          (\( s, c ) cap -> requireCap table term cap s c)
          ( subst', constrs' )
          (Set.toList requirements)
  where
    term = resolve subst rawTerm

unifyTerms :: DeriveTable -> GExpr -> GExpr -> Subst -> Constrs -> Maybe ( Subst, Constrs )
unifyTerms table left right subst constrs = case ( resolve subst left, resolve subst right ) of
  ( GVar v, GVar u )
    | v == u -> Just ( subst, constrs )
    | otherwise -> bindVar table v (GVar u) subst constrs
  ( GVar v, term ) -> bindVar table v term subst constrs
  ( term, GVar u ) -> bindVar table u term subst constrs
  ( GCon f as, GCon g bs )
    | f == g, length as == length bs
      -> foldM (\( s, c ) ( x, y ) -> unifyTerms table x y s c) ( subst, constrs ) (zip as bs)
  _ -> Nothing

-- | Merge two item contexts.  Bindings from the second context are applied on
-- top of the first one; shared variables are unified, not overwritten.
mergeContext :: DeriveTable -> Subst -> Constrs -> Subst -> Constrs -> Maybe ( Subst, Constrs )
mergeContext table subst1 constrs1 subst2 constrs2 = do
  ( subst', constrs' ) <- foldM addBinding ( subst1, constrs1 ) (IntMap.toList subst2)
  foldM addConstraint ( subst', constrs' ) (IntMap.toList constrs2)
  where
    addBinding ( subst, constrs ) ( var, term ) = case IntMap.lookup var subst of
      Just existing -> unifyTerms table existing term subst constrs
      Nothing       -> bindVar table var term subst constrs

    addConstraint ( subst, constrs ) ( var, caps )
      = foldM
        (\( subst', constrs' ) cap -> requireCap table (GVar var) cap subst' constrs')
        ( subst, constrs )
        (Set.toList caps)
