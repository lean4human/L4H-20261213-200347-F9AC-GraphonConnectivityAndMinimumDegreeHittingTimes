-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.Graph.Graphon.PriorityProcess

open D5.S3.Combinatorics.Graph.Graphon Filter MeasureTheory Set
open scoped Asymptotics ENNReal Topology unitInterval

/-- Conjecture 5.1 of Constanza Gacitúa Fuentes, Marcos Kiwi and Matías Pavez-Signé,
*Graphon hitting times: connectivity and minimum degree*, arXiv:2611.33540v1 (2026).

The convergence theorem is
`D5.S3.Combinatorics.Graph.Graphon.graphon_priority_coincidentHits_tendsto_one`.
https://github.com/the-omega-institute/trureturing/blob/3b461d0bd2ce2178c3804e4a5ae7a24deeaac162/D5/S3/Combinatorics/Graph/Graphon/PriorityProcess.lean
-/
theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro W hSym hW hConn hTail K hK
  let r := K - 1
  have hr : r + 1 = K := by
    dsimp [r]
    omega
  have hDeletionSize (m : ℕ) : m ≤ r ↔ m < K := by omega
  have hKernel : KernelConnected (volume : Measure I) (graphonKernel W) := by
    have hMeas : Measurable (graphonKernel W) := measurable_subtype_coe.comp hW
    have hBounds (z : I × I) : graphonKernel W z ∈ Icc (0 : ℝ) 1 := (W z.1 z.2).2
    have hIntegrable : Integrable (graphonKernel W) ((volume : Measure I).prod volume) :=
      Integrable.of_mem_Icc 0 1 hMeas.aemeasurable (Filter.Eventually.of_forall hBounds)
    unfold KernelConnected
    intro A hA hLeft hRight
    have hCutIntegrable : IntegrableOn (graphonKernel W) (A ×ˢ Aᶜ)
        ((volume : Measure I).prod volume) :=
      hIntegrable.integrableOn
    apply ENNReal.ofReal_pos.mp
    calc
      0 < ∫⁻ x in A, ∫⁻ y in Aᶜ, ENNReal.ofReal (graphonKernel W (x, y)) := by
        change 0 < wpGraphonCutMass W A Aᶜ
        exact hConn A hA hLeft hRight
      _ = ∫⁻ z in A ×ˢ Aᶜ, ENNReal.ofReal (graphonKernel W z)
          ∂((volume : Measure I).prod volume) := by
        symm
        exact setLIntegral_prod _ (ENNReal.measurable_ofReal.comp hMeas).aemeasurable
      _ = ENNReal.ofReal (∫ z in A ×ˢ Aᶜ, graphonKernel W z
          ∂((volume : Measure I).prod volume)) :=
        (ofReal_integral_eq_lintegral_ofReal hCutIntegrable
          (Filter.Eventually.of_forall fun z => (hBounds z).1)).symm
  have hDegreeTail : (fun t : ℝ => (volume : Measure I).real
      {x | graphonDegree volume W x ≤ t}) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) := by
    have hTailFn : (fun t : ℝ => (volume : Measure I).real
        {x | graphonDegree volume W x ≤ t}) = wpGraphonTail W := by
      funext t
      rfl
    rw [hTailFn]
    exact hTail
  have hLaw (n : ℕ) : graphonCommonLaw n = wpGraphonLaw n := rfl
  -- These parameters supply the auxiliary ranks. The prefix and last stage are independent of them.
  let p : ∀ n, (Fin n → I) → I := fun _ _ => 0
  let q : ℕ → I := fun _ => 0
  let ranks (n : ℕ) := graphonPriorityRanks W hSym (p n) (q n)
  have hLimit : Tendsto (fun n => (graphonCommonLaw n).real ((ranks n).coincidentHits r))
      atTop (𝓝 1) :=
    graphon_priority_coincidentHits_tendsto_one hSym hW hKernel hDegreeTail r p q
  refine hLimit.congr' ?_
  filter_upwards [eventually_ge_atTop (K + 1)] with n hn
  have hnK : K < n := by omega
  have hEvent : (ranks n).coincidentHits r = wpGraphonCoincidentHits W hSym K := by
    ext ω
    let G := wpGraphonHost W hSym ω
    have hHost : graphonCommonHost W hSym ω = G := by
      ext i j
      change (graphonCommonHost W hSym ω).Adj i j ↔
        ω.1.2 s(i, j) ≤ W (ω.1.1 i) (ω.1.1 j) ∧ i ≠ j
      by_cases hij : i = j <;>
        simpa [fixedTypeWeights_mk, hij] using graphonCommonHost_adj hSym ω i j
    have hPrefix (k : ℕ) : (ranks n).graph ω k = wpGraphonPrefix G ω.2 k := by
      change priorityPrefix (graphonCommonHost W hSym ω)
        (realizedPriorityOrder (graphonCommonHost W hSym ω) ω.2) k = _
      calc
        _ = priorityPrefix G (realizedPriorityOrder G ω.2) k :=
          congrArg (fun H => priorityPrefix H (realizedPriorityOrder H ω.2) k) hHost
        _ = _ := rfl
    have hLast : (ranks n).last ω = wpGraphonHostSize G := by
      change Fintype.card (graphonCommonHost W hSym ω).edgeSet = _
      exact congrArg wpGraphonHostSize hHost
    have hDegree : (ranks n).degreeStages r ω = wpGraphonDegreeStages G ω.2 K := by
      ext k
      simp only [EndpointRanks.degreeStages, wpGraphonDegreeStages, Set.mem_setOf_eq,
        hLast, hPrefix, hr]
    have hConnectivity :
        (ranks n).connectivityStages r ω = wpGraphonConnectivityStages G ω.2 K := by
      ext k
      simp only [EndpointRanks.connectivityStages, wpGraphonConnectivityStages, Set.mem_setOf_eq,
        hLast, hPrefix, hDeletionSize, hnK, true_and]
    change (∃ k, IsLeast ((ranks n).degreeStages r ω) k ∧
        IsLeast ((ranks n).connectivityStages r ω) k) ↔
      (∃ k, IsLeast (wpGraphonDegreeStages G ω.2 K) k ∧
        IsLeast (wpGraphonConnectivityStages G ω.2 K) k)
    rw [hDegree, hConnectivity]
  change (graphonCommonLaw n).real ((ranks n).coincidentHits r) =
    (wpGraphonLaw n).real (wpGraphonCoincidentHits W hSym K)
  rw [hLaw n, hEvent]
