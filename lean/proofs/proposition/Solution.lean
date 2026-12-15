-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.Graph.Graphon.PriorityProcess

open D5.S3.Combinatorics.Graph.Graphon Filter MeasureTheory Set
open scoped Asymptotics ENNReal Topology unitInterval

/-- Conjecture 5.1 of Constanza Gacitúa Fuentes, Marcos Kiwi and Matías Pavez-Signé,
*Graphon hitting times: connectivity and minimum degree*, arXiv:2611.33540v1 (2026).

The convergence theorem is
`D5.S3.Combinatorics.Graph.Graphon.graphon_priority_coincidentHits_tendsto_one`.
https://github.com/the-omega-institute/trureturing/blob/3b461d0bd2ce2178c3804e4a5ae7a24deeaac162/D5/S3/Combinatorics/Graph/Graphon/PriorityProcess.lean#L853-L879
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
    first
    | exact hConn
    | unfold KernelConnected
      intro A hA hLeft hRight
      have hPositive : 0 < (volume : Measure I) A := by
        first
        | exact hLeft
        | exact lt_of_le_of_ne (zero_le _) (Ne.symm hLeft)
      have hComplement : 0 < (volume : Measure I) Aᶜ := by
        first
        | exact hRight
        | exact lt_of_le_of_ne (zero_le _) (Ne.symm hRight)
        | rw [measure_compl hA (measure_ne_top (volume : Measure I) A)]
          apply tsub_pos_iff_lt.mpr
          simpa only [measure_univ] using hRight
      have hCut : 0 < ∫⁻ x in A, ∫⁻ y in Aᶜ, graphonKernel W x y := by
        simpa only [wpGraphonCutMass, graphonKernel] using hConn A hA hPositive hComplement
      first
      | exact hCut
      | exact ne_of_gt hCut
      | change 0 < ∫⁻ z in A ×ˢ Aᶜ, graphonKernel W z.1 z.2
          ∂((volume : Measure I).prod volume)
        have hMeas : Measurable (fun z : I × I => graphonKernel W z.1 z.2) := by
          simpa only [graphonKernel, Function.uncurry] using
            ENNReal.measurable_ofReal.comp (continuous_subtype_val.measurable.comp hW)
        rw [setLIntegral_prod _ hMeas.aemeasurable]
        exact hCut
  have hDegreeTail : (fun t : ℝ => (volume : Measure I).real
      {x | graphonDegree volume W x ≤ t}) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ => t) := by
    simpa only [wpGraphonTail, wpGraphonDegree, graphonDegree] using hTail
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
