/-
Is π^π^π^π an integer?  Not if Schanuel's conjecture holds.

This file proves, FROM SCHANUEL'S CONJECTURE AS A HYPOTHESIS, that every power tower
π, π^π, π^π^π, π^π^π^π, … is transcendental, and that the towers together with log π are
algebraically independent over ℚ.  In particular π^π^π^π is not an integer.

`PiTower.Schanuel` is word for word the statement of `OAI.NumberTheory.Transcendence.schanuel` in
OpenAI's December 2026 release (github.com/openai/math).  Nothing here proves it, and this file
does not build or re-verify OpenAI's proof.  The deduction itself is classical.

Argument.  Put L = log π, t₀ = π, t_{k+1} = π^{t_k} = exp(L·t_k).  Apply Schanuel to
  (iπ, L, L·t₀, …, L·t_{n-1}),   with exponentials   (−1, t₀, t₁, …, t_n).
These n+2 numbers are ℚ-linearly independent as soon as 1, t₀, …, t_{n-1} are, and that follows
from the previous step.  The field they generate with their exponentials is algebraic over
ℚ(L, t₀, …, t_n), which has n+2 generators, so transcendence degree ≥ n+2 forces the generators
to be algebraically independent.

Checked with Lean 4.33.1 + Mathlib 0df444a.  Axioms: propext, Classical.choice, Quot.sound.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational

open Real MvPolynomial

namespace PiTower

/-- Schanuel's conjecture, in the form of OpenAI's `OAI.NumberTheory.Transcendence.schanuel`. -/
def Schanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- The power towers: `tow 0 = π`, `tow 1 = π^π`, `tow 2 = π^π^π`, `tow 3 = π^π^π^π`, … -/
noncomputable def tow : ℕ → ℝ
  | 0 => π
  | n + 1 => π ^ tow n

/-- Multipliers `1, t₀, t₁, …`. -/
noncomputable def U : ℕ → ℝ
  | 0 => 1
  | n + 1 => tow n

/-- Generators `log π, t₀, t₁, …`. -/
noncomputable def G : ℕ → ℝ
  | 0 => Real.log π
  | n + 1 => tow n

/-- The Schanuel tuple `iπ, L·1, L·t₀, L·t₁, …`. -/
noncomputable def Z : ℕ → ℂ
  | 0 => Complex.I * π
  | n + 1 => ((Real.log π * U n : ℝ) : ℂ)

theorem log_pi_pos : 0 < Real.log π := Real.log_pos (by linarith [Real.pi_gt_three])

theorem exp_log_mul_U (k : ℕ) : Real.exp (Real.log π * U k) = tow k := by
  cases k with
  | zero => simp [U, tow, Real.exp_log Real.pi_pos]
  | succ m => simp only [U, tow]; rw [Real.rpow_def_of_pos Real.pi_pos]

theorem cexp_Z_zero : Complex.exp (Z 0) = -1 := by
  simp only [Z]; rw [mul_comm]; exact Complex.exp_pi_mul_I

theorem cexp_Z_succ (k : ℕ) : Complex.exp (Z (k + 1)) = (tow k : ℂ) := by
  simp only [Z]; rw [← Complex.ofReal_exp, exp_log_mul_U]

/-- If a field of transcendence degree at least `m` lies inside `ℚ(i, g₁, …, g_m)`, then
`g₁, …, g_m` are algebraically independent. -/
theorem algebraicIndependent_of_le_trdeg {m : ℕ} (g : Fin m → ℂ) (K : IntermediateField ℚ ℂ)
    (hK : K ≤ IntermediateField.adjoin ℚ (insert Complex.I (Set.range g)))
    (h : (m : Cardinal) ≤ Algebra.trdeg ℚ K) : AlgebraicIndependent ℚ g := by
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (insert Complex.I (Set.range g))
  let x : Fin m → E := fun i =>
    ⟨g i, IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) E := by
    refine ⟨fun y => ?_⟩
    obtain ⟨y, hy⟩ := y
    induction hy using IntermediateField.adjoin_induction with
    | mem c hc =>
      rcases hc with rfl | ⟨i, rfl⟩
      · have hI : IsAlgebraic ℚ (⟨Complex.I, IntermediateField.subset_adjoin _ _
            (Set.mem_insert _ _)⟩ : E) := by
          refine ⟨Polynomial.X ^ 2 + Polynomial.C 1,
            (Polynomial.monic_X_pow_add_C (1 : ℚ) (by norm_num)).ne_zero, ?_⟩
          apply Subtype.ext
          simp
        exact hI.extendScalars (algebraMap ℚ (Algebra.adjoin ℚ (Set.range x))).injective
      · exact isAlgebraic_algebraMap
          (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range x))
    | algebraMap q =>
      exact isAlgebraic_algebraMap (algebraMap ℚ (Algebra.adjoin ℚ (Set.range x)) q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | inv a ha iha => exact iha.inv
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg ℚ E := by
    rw [Cardinal.mk_fin]
    exact h.trans (trdeg_le_of_injective (IntermediateField.inclusion hK)
      (IntermediateField.inclusion_injective hK))
  have hb : IsTranscendenceBasis ℚ x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ x hle
  exact hb.1.map' (f := E.val) Subtype.val_injective

/-- One application of Schanuel: if `1, t₀, …, t_{n-1}` are ℚ-linearly independent, then
`log π, t₀, …, t_n` are algebraically independent. -/
theorem step (hS : Schanuel) (n : ℕ)
    (hU : ∀ c : Fin (n + 1) → ℚ, ∑ j : Fin (n + 1), (c j : ℝ) * U j = 0 → ∀ j, c j = 0) :
    AlgebraicIndependent ℚ (fun i : Fin (n + 2) => (G i : ℂ)) := by
  have hlin : LinearIndependent ℚ (fun i : Fin (n + 2) => Z i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have h1 : ∀ (q : ℚ) (w : ℂ), q • w = ((q : ℝ) : ℂ) * w := fun q w => by
      rw [Rat.smul_def]; push_cast; rfl
    simp only [h1] at hc
    have him := congrArg Complex.im hc
    have hre := congrArg Complex.re hc
    simp [Z, Complex.im_sum, Complex.re_sum] at him hre
    have h0 : c 0 = 0 := by simpa [Real.pi_ne_zero] using him
    have hs : ∑ j : Fin (n + 1), (c j.succ : ℝ) * U j = 0 := by
      have : Real.log π * ∑ j : Fin (n + 1), (c j.succ : ℝ) * U j = 0 := by
        rw [Finset.mul_sum, ← hre]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      exact (mul_eq_zero.mp this).resolve_left log_pi_pos.ne'
    have hall := hU (fun j => c j.succ) hs
    intro i
    exact Fin.cases h0 (fun j => hall j) i
  have h := hS (n + 2) _ hlin
  refine algebraicIndependent_of_le_trdeg _ _ ?_ (by exact_mod_cast h)
  set E := IntermediateField.adjoin ℚ
    (insert Complex.I (Set.range fun i : Fin (n + 2) => ((G i : ℝ) : ℂ))) with hE
  have hI : Complex.I ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hG : ∀ k, k < n + 2 → ((G k : ℝ) : ℂ) ∈ E := fun k hk =>
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨⟨k, hk⟩, rfl⟩)
  have hZ : ∀ k, k < n + 2 → Z k ∈ E := by
    intro k hk
    cases k with
    | zero =>
      have : (Complex.I * π : ℂ) = Complex.I * ((G 1 : ℝ) : ℂ) := by simp [G, tow]
      simp only [Z]; rw [this]
      exact mul_mem hI (hG 1 (by omega))
    | succ m =>
      simp only [Z]; push_cast
      refine mul_mem (by simpa [G] using hG 0 (by omega)) ?_
      cases m with
      | zero => simp [U]
      | succ l => simpa [U, G] using hG (l + 1) (by omega)
  have hexp : ∀ k, k < n + 2 → Complex.exp (Z k) ∈ E := by
    intro k hk
    cases k with
    | zero => rw [cexp_Z_zero]; exact neg_mem (one_mem _)
    | succ m => rw [cexp_Z_succ]; simpa [G] using hG (m + 1) hk
  rw [IntermediateField.adjoin_le_iff]
  rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hZ i i.2
  · exact hexp i i.2

/-- Algebraic independence of `log π, t₀, …, t_n` gives linear independence of `1, t₀, …, t_n`. -/
theorem U_indep_of_G (n : ℕ)
    (hG : AlgebraicIndependent ℚ (fun i : Fin (n + 2) => ((G i : ℝ) : ℂ)))
    (c : Fin (n + 2) → ℚ) (hc : ∑ j : Fin (n + 2), (c j : ℝ) * U j = 0) : ∀ j, c j = 0 := by
  let p : MvPolynomial (Fin (n + 2)) ℚ := C (c 0) + ∑ j : Fin (n + 1), C (c j.succ) * X j.succ
  have hp : aeval (fun i : Fin (n + 2) => ((G i : ℝ) : ℂ)) p = 0 := by
    have : aeval (fun i : Fin (n + 2) => ((G i : ℝ) : ℂ)) p
        = ((∑ j : Fin (n + 2), (c j : ℝ) * U j : ℝ) : ℂ) := by
      simp [p, Fin.sum_univ_succ, U, G]
    rw [this, hc]; simp
  have hp0 : p = 0 := by
    have hinj := hG
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hinj
    exact hinj _ hp
  have e0 : c 0 = 0 := by
    have := congrArg (eval (fun _ => (0 : ℚ))) hp0
    simpa [p] using this
  intro j
  refine Fin.cases e0 (fun k => ?_) j
  have := congrArg (eval (Pi.single k.succ (1 : ℚ))) hp0
  simpa [p, e0, Pi.single_apply, Fin.succ_inj] using this

/-- **Main theorem.** Given Schanuel's conjecture, `log π, π, π^π, π^π^π, …` (any finite initial
segment) are algebraically independent over ℚ. -/
theorem algebraicIndependent_G (hS : Schanuel) :
    ∀ n : ℕ, AlgebraicIndependent ℚ (fun i : Fin (n + 2) => ((G i : ℝ) : ℂ))
  | 0 => step hS 0 (by
      intro c hc j
      have h : (c 0 : ℝ) = 0 := by simpa [U] using hc
      have h0 : c 0 = 0 := by exact_mod_cast h
      obtain ⟨j, hj⟩ := j
      have hj0 : j = 0 := by omega
      subst hj0
      exact h0)
  | n + 1 => step hS (n + 1) (U_indep_of_G n (algebraicIndependent_G hS n))

/-- The same over the reals. -/
theorem algebraicIndependent_G_real (hS : Schanuel) (n : ℕ) :
    AlgebraicIndependent ℚ (fun i : Fin (n + 2) => G i) :=
  AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) (algebraicIndependent_G hS n)

/-- Given Schanuel's conjecture, every power tower of π is transcendental. -/
theorem transcendental_tow (hS : Schanuel) (n : ℕ) : Transcendental ℚ (tow n) := by
  have h := (algebraicIndependent_G_real hS n).transcendental (Fin.last (n + 1))
  simpa [G] using h

theorem irrational_tow (hS : Schanuel) (n : ℕ) : Irrational (tow n) :=
  (transcendental_tow hS n).irrational

theorem tow_ne_int (hS : Schanuel) (n : ℕ) (k : ℤ) : tow n ≠ k := by
  intro h
  exact (irrational_tow hS n).ne_int k h

/-- **Given Schanuel's conjecture, π^π^π^π is transcendental.** -/
theorem transcendental_pi_pow_pi_pow_pi_pow_pi (hS : Schanuel) :
    Transcendental ℚ (π ^ π ^ π ^ π) := by
  simpa [tow] using transcendental_tow hS 3

/-- **Given Schanuel's conjecture, π^π^π^π is not an integer.** -/
theorem pi_pow_pi_pow_pi_pow_pi_ne_int (hS : Schanuel) (k : ℤ) : π ^ π ^ π ^ π ≠ k := by
  simpa [tow] using tow_ne_int hS 3 k

/-- Given Schanuel's conjecture, `log π, π, π^π, π^π^π, π^π^π^π` are algebraically independent. -/
theorem algebraicIndependent_five (hS : Schanuel) :
    AlgebraicIndependent ℚ ![Real.log π, π, π ^ π, π ^ π ^ π, π ^ π ^ π ^ π] := by
  convert algebraicIndependent_G_real hS 3 using 1
  ext i
  fin_cases i <;> simp [G, tow]

/-- Select any finite list of distinct indices, in any order. Index zero gives log π,
and index h > 0 gives the tower of height h. -/
theorem algebraicIndependent_selection (hS : Schanuel) {m : ℕ} (f : Fin m → ℕ)
    (hf : Function.Injective f) : AlgebraicIndependent ℚ (G ∘ f) := by
  let n := Finset.univ.sup f
  let g : Fin m → Fin (n + 2) := fun j =>
    ⟨f j, by
      have h : f j ≤ n := Finset.le_sup (f := f) (Finset.mem_univ j)
      omega⟩
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Fin.val h)
  exact (algebraicIndependent_G_real hS n).comp g hg

end PiTower

#print axioms PiTower.algebraicIndependent_G
#print axioms PiTower.transcendental_pi_pow_pi_pow_pi_pow_pi
#print axioms PiTower.pi_pow_pi_pow_pi_pow_pi_ne_int
#print axioms PiTower.algebraicIndependent_five
#print axioms PiTower.algebraicIndependent_selection
