import Target
import Mathlib

open SimpleGraph

private theorem removedDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (M : Set (Sym2 V)) (hM : M ⊆ G.edgeSet) (v : V) :
    ((G.deleteEdges M).neighborSet v).ncard + {e ∈ M | v ∈ e}.ncard =
      (G.neighborSet v).ncard := by
  classical
  rw [ncard_neighborSet, ncard_neighborSet, ← ncard_incidenceSet, ← ncard_incidenceSet]
  have equal : (G.deleteEdges M).incidenceSet v =
      G.incidenceSet v \ {e ∈ M | v ∈ e} := by
    ext e
    simp only [incidenceSet, edgeSet_deleteEdges, Set.mem_ofPred_eq, Set.mem_sdiff]
    tauto
  have hsub : {e ∈ M | v ∈ e} ⊆ G.incidenceSet v :=
    fun e h => ⟨hM h.1, h.2⟩
  rw [equal]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub

private theorem perfectEdgeMatching_iff {V : Type} (M : Set (Sym2 V)) :
    perfectEdgeMatching M ↔ ∀ v : V, {e ∈ M | v ∈ e}.ncard = 1 := by
  simp only [perfectEdgeMatching]
  apply forall_congr'
  intro v
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨e, he, hu⟩
    refine ⟨e, ?_⟩
    ext f
    exact ⟨fun h => Set.mem_singleton_iff.mpr (hu f h), fun h => (Set.mem_singleton_iff.mp h).symm ▸ he⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ?_, ?_⟩
    · change e ∈ {f ∈ M | v ∈ f}
      simp [he]
    · intro f hf
      change f ∈ {g ∈ M | v ∈ g} at hf
      simpa [he] using hf

private theorem cycleDegree {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    spanningCycle H ↔ H.Connected ∧ ∀ v, (H.neighborSet v).ncard = 2 := by
  constructor
  · rintro ⟨v, p, hp, hcover⟩
    have hequal : p.toSubgraph.spanningCoe = H := by
      apply le_antisymm p.toSubgraph.spanningCoe_le
      intro x y hxy
      have hmem := hcover s(x,y) hxy
      exact p.mem_edges_toSubgraph.mpr hmem
    refine ⟨hp.connected, fun v => ?_⟩
    rw [← hequal]
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two
      (hp.mem_support v)
  · rintro ⟨hc, hdeg⟩
    classical
    obtain ⟨v⟩ := hc.nonempty
    have hnonempty : (H.neighborSet v).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hdeg]; decide)
    let c := H.connectedComponentMk v
    have hv : v ∈ c.supp := by simp [c]
    have hcycles : H.IsCycles := fun v _ => hdeg v
    obtain ⟨p, hp, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hnonempty
    have hin (w : V) : w ∈ p.toSubgraph.verts := by
      rw [hverts, ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.eq.mpr (hc.preconnected w v)
    have hfull : p.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
        ⟨hp, fun w => p.mem_verts_toSubgraph.mp (hin w)⟩
    have hneighbors (w : V) : p.toSubgraph.neighborSet w = H.neighborSet w :=
      Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset w)
        (by rw [hdeg, hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp (hin w))]) (Set.toFinite _)
    refine ⟨v, p, hfull, ?_⟩
    intro e he
    revert he
    refine Sym2.inductionOn e ?_
    intro x y he
    apply p.mem_edges_toSubgraph.mp
    change y ∈ p.toSubgraph.neighborSet x
    rw [hneighbors]
    exact he

theorem wishpool_solution : wishpool_target_prop := by
  intro n G hn
  intro hdeg M hM
  rw [cycleDegree, perfectEdgeMatching_iff]
  constructor
  · rintro ⟨hc, ht⟩
    refine ⟨fun v => ?_, hc⟩
    have h := removedDegree G M hM v
    rw [hdeg, ht] at h
    omega
  · rintro ⟨hm, hc⟩
    refine ⟨hc, fun v => ?_⟩
    have h := removedDegree G M hM v
    rw [hdeg, hm] at h
    omega
