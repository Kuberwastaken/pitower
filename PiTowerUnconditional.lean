/-
Optional bridge to openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Run tools/build_unconditional.sh on a large Linux host. The standalone CI
does not build this target. The shared deduction is compiled from PiTower.lean.
-/
import PiTower
import OAI.NumberTheory.Transcendence.Schanuel

namespace PiTower.Unconditional

open Real

/-- OpenAI's theorem, in the form the deduction consumes. -/
theorem schanuel : PiTower.Schanuel :=
  fun n z hz => OAI.NumberTheory.Transcendence.schanuel n z hz

/-- π^π^π^π is not an integer. -/
theorem pi_pow_pi_pow_pi_pow_pi_ne_int (k : ℤ) : π ^ π ^ π ^ π ≠ k :=
  PiTower.pi_pow_pi_pow_pi_pow_pi_ne_int schanuel k

/-- π^π^π^π is transcendental. -/
theorem transcendental_pi_pow_pi_pow_pi_pow_pi : Transcendental ℚ (π ^ π ^ π ^ π) :=
  PiTower.transcendental_pi_pow_pi_pow_pi_pow_pi schanuel

/-- Every power tower of π is transcendental. -/
theorem transcendental_tow (n : ℕ) : Transcendental ℚ (PiTower.tow n) :=
  PiTower.transcendental_tow schanuel n

/-- log π, π, π^π, π^π^π, π^π^π^π are algebraically independent over ℚ. -/
theorem algebraicIndependent_five :
    AlgebraicIndependent ℚ ![Real.log π, π, π ^ π, π ^ π ^ π, π ^ π ^ π ^ π] :=
  PiTower.algebraicIndependent_five schanuel

/-- Algebraic independence for every finite initial segment, including log π. -/
theorem algebraicIndependent_G_real (n : ℕ) :
    AlgebraicIndependent ℚ (fun i : Fin (n + 2) => PiTower.G i) :=
  PiTower.algebraicIndependent_G_real schanuel n

/-- Arbitrary distinct selections from log π and the towers. -/
theorem algebraicIndependent_selection {m : ℕ} (f : Fin m → ℕ) (hf : Function.Injective f) :
    AlgebraicIndependent ℚ (PiTower.G ∘ f) :=
  PiTower.algebraicIndependent_selection schanuel f hf

end PiTower.Unconditional

#print axioms PiTower.Unconditional.algebraicIndependent_G_real

#print axioms PiTower.Unconditional.pi_pow_pi_pow_pi_pow_pi_ne_int
#print axioms PiTower.Unconditional.transcendental_pi_pow_pi_pow_pi_pow_pi
#print axioms PiTower.Unconditional.transcendental_tow
#print axioms PiTower.Unconditional.algebraicIndependent_five
#print axioms PiTower.Unconditional.algebraicIndependent_selection
