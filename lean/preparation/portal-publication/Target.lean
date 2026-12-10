import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p r : ℕ) (m : Fin r → ℕ),
    let Index := Fin p ⊕ (Σ h : Fin r, {ij : Fin (m h) × Fin (m h) // ij.1 ≤ ij.2})
    let upper (h : Fin r) (i j : Fin (m h)) (hij : i ≤ j) : Index :=
      Sum.inr ⟨h, ⟨(i, j), hij⟩⟩
    let diagonal : Index → Prop :=
      Sum.elim (fun _ => True) (fun block => block.2.val.1 = block.2.val.2)
    let upperEntry (x : Index → ℝ) (h : Fin r) (i j : Fin (m h)) (hij : i ≤ j) : ℝ :=
      if i = j then x (upper h i j hij) else x (upper h i j hij) / Real.sqrt 2
    let smat (x : Index → ℝ) (h : Fin r) (i j : Fin (m h)) : ℝ :=
      if hij : i ≤ j then upperEntry x h i j hij
      else upperEntry x h j i (le_of_lt (lt_of_not_ge hij))
    let quadraticForm {α : Type} [Fintype α] (A : α → α → ℝ) (x : α → ℝ) : ℝ :=
      Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => x i * A i j * x j))
    let inProduct (x : Index → ℝ) : Prop :=
      (∀ i : Fin p, 0 ≤ x (Sum.inl i)) ∧
      (∀ (h : Fin r) (v : Fin (m h) → ℝ), 0 ≤ quadraticForm (smat x h) v)
    let posSemidef (X : Index → Index → ℝ) : Prop :=
      (∀ i j, X i j = X j i) ∧ (∀ x : Index → ℝ, 0 ≤ quadraticForm X x)
    let zvp (X : Index → Index → ℝ) : Prop :=
      posSemidef X ∧
      (∀ i j, diagonal i → diagonal j → i ≠ j → 0 ≤ X i j) ∧
      (∀ (h : Fin r) (i j : Fin (m h)) (hij : i < j),
        let ii := upper h i i le_rfl
        let jj := upper h j j le_rfl
        let ij := upper h i j (le_of_lt hij)
        X ij ij ≤ 2 * X ii jj)
    let bd (X : Index → Index → ℝ) : Prop :=
      posSemidef X ∧
      (∀ x, inProduct x →
        inProduct (fun i => Finset.sum Finset.univ (fun j => X i j * x j)))
    let allScalar : Prop := ∀ h : Fin r, m h ≤ 1
    let singleSizeTwo : Prop :=
      p = 0 ∧ ∃ h : Fin r, m h = 2 ∧ ∀ k : Fin r, k ≠ h → m k = 0
    ((∀ X : Index → Index → ℝ, zvp X → bd X) ↔ (allScalar ∨ singleSizeTwo)) ∧
    ((∀ X : Index → Index → ℝ, bd X → zvp X) ↔ allScalar)
