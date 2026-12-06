{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Ring.DensePolynomialLaws (R : CommutativeRing 0ℓ 0ℓ) where

open import Polynomial.DenseLaws R public
