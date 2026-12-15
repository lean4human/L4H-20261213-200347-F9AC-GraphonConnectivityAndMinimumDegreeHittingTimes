import Mathlib

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal Topology unitInterval

abbrev wpGraphonMarks (n : ℕ) := Sym2 (Fin n) → I

abbrev wpGraphonOutcome (n : ℕ) := ((Fin n → I) × wpGraphonMarks n) × wpGraphonMarks n

noncomputable def wpGraphonLaw (n : ℕ) : Measure (wpGraphonOutcome n) :=
  let types := Measure.pi (fun _ : Fin n => (volume : Measure I))
  let marks := Measure.pi (fun _ : Sym2 (Fin n) => (volume : Measure I))
  (types.prod marks).prod marks

noncomputable def wpGraphonDegree (W : I → I → I) (x : I) : ℝ :=
  ∫ y, (W x y : ℝ) ∂(volume : Measure I)

noncomputable def wpGraphonTail (W : I → I → I) (t : ℝ) : ℝ :=
  (volume : Measure I).real {x | wpGraphonDegree W x ≤ t}

noncomputable def wpGraphonCutMass (W : I → I → I) (A B : Set I) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (W x y : ℝ)

def wpGraphonConnected (W : I → I → I) : Prop :=
  ∀ A : Set I, MeasurableSet A → 0 < (volume : Measure I) A →
    0 < (volume : Measure I) Aᶜ → 0 < wpGraphonCutMass W A Aᶜ

def wpGraphonHost {n : ℕ} (W : I → I → I) (hSym : ∀ x y, W x y = W y x)
    (ω : wpGraphonOutcome n) : SimpleGraph (Fin n) where
  Adj i j := ω.1.2 s(i, j) ≤ W (ω.1.1 i) (ω.1.1 j) ∧ i ≠ j
  symm := ⟨by
    intro i j h
    refine ⟨?_, h.2.symm⟩
    rw [Sym2.eq_swap, hSym (ω.1.1 j) (ω.1.1 i)]
    exact h.1⟩
  loopless := ⟨fun i h => h.2 rfl⟩

noncomputable def wpGraphonHostSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact Fintype.card G.edgeSet

noncomputable def wpGraphonPrefix {n : ℕ} (G : SimpleGraph (Fin n))
    (priorities : wpGraphonMarks n) (k : ℕ) : SimpleGraph (Fin n) := by
  classical
  let enumerate := (Fintype.equivFin G.edgeSet).symm
  let order := (Tuple.sort (fun i => priorities (enumerate i))).trans enumerate
  exact SimpleGraph.fromEdgeSet
    {e | ∃ i : Fin (Fintype.card G.edgeSet), (i : ℕ) < k ∧ (order i : Sym2 (Fin n)) = e}

def wpGraphonDegreeStages {n : ℕ} (G : SimpleGraph (Fin n))
    (priorities : wpGraphonMarks n) (K : ℕ) : Set ℕ :=
  {k | k ≤ wpGraphonHostSize G ∧
    ∀ v, K ≤ ((wpGraphonPrefix G priorities k).neighborSet v).ncard}

def wpGraphonConnectivityStages {n : ℕ} (G : SimpleGraph (Fin n))
    (priorities : wpGraphonMarks n) (K : ℕ) : Set ℕ :=
  {k | k ≤ wpGraphonHostSize G ∧ K < n ∧
    ∀ T : Set (Fin n), T.ncard < K → ((wpGraphonPrefix G priorities k).induce Tᶜ).Connected}

def wpGraphonCoincidentHits {n : ℕ} (W : I → I → I) (hSym : ∀ x y, W x y = W y x)
    (K : ℕ) : Set (wpGraphonOutcome n) :=
  {ω | let G := wpGraphonHost W hSym ω
       ∃ k, IsLeast (wpGraphonDegreeStages G ω.2 K) k ∧
         IsLeast (wpGraphonConnectivityStages G ω.2 K) k}

def wishpool_target_prop : Prop :=
  ∀ (W : I → I → I) (hSym : ∀ x y, W x y = W y x),
    Measurable (Function.uncurry W) → wpGraphonConnected W →
    wpGraphonTail W =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) →
    ∀ K : ℕ, 2 ≤ K →
      Tendsto (fun n => (wpGraphonLaw n).real (wpGraphonCoincidentHits W hSym K)) atTop (𝓝 1)
