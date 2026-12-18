module Infera.AttributeSupport (attributeNames, isAttributeName) where

import Data.List (isSuffixOf)

attributeNames :: [String]
attributeNames = ["put_attr", "get_attr", "del_attr", "copy_term_nat"]

isAttributeName :: String -> Bool
isAttributeName n =
  n `elem` attributeNames
    || "attr_unify_hook" `isSuffixOf` n
    || "attribute_goals" `isSuffixOf` n
