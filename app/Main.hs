module Main ( main ) where

import           Htt.Filter         ( runCLI )

import           System.Environment ( getArgs )
import           System.Exit        ( exitWith )

main :: IO ()
main = getArgs >>= runCLI >>= exitWith
