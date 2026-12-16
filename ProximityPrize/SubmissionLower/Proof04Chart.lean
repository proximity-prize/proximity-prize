import ProximityPrize.SubmissionLower.Proof04Compare
import ProximityPrize.SubmissionLower.Port79_27

/-! Contract the equations from the separant open. Record the actual
minimal primes, heights, and their unchanged localized lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial
open Koala6978.Jet4.AlgGeo (cycleWeight cycleLength map_rename_castSucc_isPrime
  comap_map_rename_castSucc)

section Sat
variable {R:Type*} [CommRing R]

def sat (d:R) (I:Ideal R):Ideal R:=
  (I.map (algebraMap R (Localization.Away d))).comap (algebraMap R (Localization.Away d))

theorem mem_sat {I:Ideal R} {d x:R}:x ∈ sat d I ↔ ∃ n:ℕ,d^n*x ∈ I:=by
  change algebraMap R (Localization.Away d) x ∈ I.map _ ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers d) (Localization.Away d)]
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨_,⟨n,rfl⟩,h⟩

theorem le_sat (d:R) (I:Ideal R):I ≤ sat d I:=Ideal.le_comap_map

theorem sat_le {d:R} {I P:Ideal R} (hp:P.IsPrime) (hd:d ∉ P) (h:I ≤ P) :
    sat d I ≤ P:=by
  intro x hx
  obtain ⟨n,hn⟩:=mem_sat.mp hx
  exact (hp.mem_or_mem (h hn)).resolve_left (fun e => hd (hp.mem_of_pow_mem n e))

theorem minimal_sat {d:R} {I P:Ideal R} (hd:d ∉ P) :
    (sat d I).IsMinimalPrime P ↔ I.IsMinimalPrime P:=by
  constructor
  · intro h
    refine ⟨⟨h.isPrime,(le_sat d I).trans h.le⟩,?_⟩
    intro Q hQ hQP
    exact h.2 ⟨hQ.1,sat_le hQ.1 (fun e => hd (hQP e)) hQ.2⟩ hQP
  · intro h
    refine ⟨⟨h.isPrime,sat_le h.isPrime hd h.le⟩,?_⟩
    exact fun _ hQ => h.2 ⟨hQ.1,(le_sat d I).trans hQ.2⟩

theorem sat_cycle {d:R} {I P:Ideal R} (hp:P.IsPrime) (hd:d ∉ P) :
    cycleWeight (sat d I) P = cycleWeight I P:=by
  letI:P.IsPrime:=hp
  let L:=Localization.AtPrime P
  let φ:=algebraMap R L
  have e: (sat d I).map φ = I.map φ:=by
    apply le_antisymm _ (Ideal.map_mono (le_sat _ _))
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨n,h⟩:=mem_sat.mp hx
    have hm:=Ideal.mem_map_of_mem φ h
    rw [map_mul,map_pow] at hm
    exact ((I.map φ).unit_mul_mem_iff_mem
      (((IsLocalization.AtPrime.isUnit_to_map_iff L P d).mpr hd).pow n)).mp hm
  simp only [cycleWeight,dite_eq_left hp,cycleLength]
  rw [e]

theorem sat_minimal_avoids [IsNoetherianRing R] {d:R} {I P:Ideal R}
    (h: (sat d I).IsMinimalPrime P):d ∉ P:=by
  have hr:IsSMulRegular (R ⧸ sat d I) d:=by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem (sat d I) d).mpr
    intro x hx
    change d*x ∈ sat d I at hx
    obtain ⟨n,hn⟩:=mem_sat.mp hx
    exact mem_sat.mpr ⟨n+1,by rwa [pow_succ,mul_assoc]⟩
  have hm:P ∈ (Module.annihilator R (R ⧸ sat d I)).minimalPrimes:=by
    rw [Ideal.annihilator_quotient]
    exact h
  exact hr.notMem_of_mem_minimalPrimes hm

theorem prime_away {d:R} {P:Ideal R} (hp:P.IsPrime) (hd:d ∉ P) :
    (P.map (algebraMap R (Localization.Away d))).IsPrime:=by
  apply IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d)
    (Localization.Away d) P hp
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨n,rfl⟩ h
  exact hd (hp.mem_of_pow_mem n h)

end Sat

variable {k:Type*} [Field k]

def up {n:ℕ}:Jets k n →+* Jets k (n+1):=
  (rename Fin.castSucc).toRingHom

theorem up_ne {n:ℕ} {f:Jets k n} (hf:f ≠ 0):up f ≠ 0:=by
  exact (map_ne_zero_iff _ (rename_injective _ (Fin.castSucc_injective n))).mpr hf

theorem up_prime {n:ℕ} {f:Jets k n} (hf:Prime f):Prime (up f):=by
  have hp:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have h:= @map_rename_castSucc_isPrime n k _ (Ideal.span {f}) hp
  rw [Ideal.map_span,Set.image_singleton] at h
  exact (Ideal.span_singleton_prime (up_ne hf.ne_zero)).mp h

theorem up_mem {n:ℕ} (f g:Jets k n) :
    up g ∈ Ideal.span {up f} ↔ g ∈ Ideal.span {f}:=by
  have h:=comap_map_rename_castSucc (Ideal.span {f})
  rw [Ideal.map_span,Set.image_singleton] at h
  exact SetLike.ext_iff.mp h g

def graphEq {n:ℕ} (a c:Jets k n):Jets k (n+1):=up a + up c * MvPolynomial.X (Fin.last n)

private def plug {n:ℕ} {B:Type*} [CommRing B] (j:Jets k n →+* B) (z:B) :
    Jets k (n+1) →+* B:=
  eval₂Hom (j.comp C) (Fin.lastCases z (fun i => j (MvPolynomial.X i)))

private theorem plug_up {n:ℕ} {B:Type*} [CommRing B] (j:Jets k n →+* B) (z:B)
    (f:Jets k n):plug j z (up f) = j f:=by
  have e: (plug j z).comp up = j:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [plug,up]
    · intro i
      simp [plug,up]
  exact RingHom.congr_fun e f

private theorem plug_graph {n:ℕ} {B:Type*} [CommRing B] (j:Jets k n →+* B) (z:B)
    (a c:Jets k n):plug j z (graphEq a c) = j a + j c * z:=by
  rw [graphEq,map_add,map_mul,plug_up,plug_up,plug,eval₂Hom_X',Fin.lastCases_last]

theorem proper_graph {n:ℕ} {f c:Jets k n} (a:Jets k n) (hc:c ∉ Ideal.span {f}) :
    graphEq a c ∉ Ideal.span {up f}:=by
  intro hm
  obtain ⟨p,hp⟩:=Ideal.mem_span_singleton.mp hm
  have h (z:Jets k n):a + c*z ∈ Ideal.span {f}:=by
    have he:=congrArg (plug (RingHom.id _) z) hp
    rw [plug_graph,map_mul,plug_up] at he
    exact Ideal.mem_span_singleton.mpr ⟨_,he⟩
  have h₀:a ∈ Ideal.span {f}:=by simpa using h 0
  have h₁:a+c ∈ Ideal.span {f}:=by simpa using h 1
  exact hc (((Ideal.span {f}).add_mem_iff_right h₀).mp h₁)

private abbrev base (c:Jets k 4):=algebraMap (Jets k 4) (Localization.Away c)
private def solve (a c:Jets k 4):Jets k 5 →+* Localization.Away c:=
  plug (base c) (-(base c a) * IsLocalization.Away.invSelf c)

private theorem solve_graph (a c:Jets k 4):solve a c (graphEq a c) = 0:=by
  have h:base c c * IsLocalization.Away.invSelf c = 1:=
    IsLocalization.Away.mul_invSelf c
  rw [solve,plug_graph,mul_left_comm (base c c),h,mul_one,add_neg_cancel]

private theorem factor_graph (a c:Jets k 4) {B:Type*} [CommRing B]
    (j:Jets k 5 →+* B) (h:IsUnit (j (up c))) (hg:j (graphEq a c) = 0) :
    j = (IsLocalization.Away.lift c (g:=j.comp up) h).comp (solve a c):=by
  let ψ:= (IsLocalization.Away.lift c (g:=j.comp up) h).comp (solve a c)
  have old (w:Jets k 4):ψ (up w) = j (up w):=by
    dsimp only [ψ,RingHom.comp_apply,solve]
    rw [plug_up]
    exact IsLocalization.Away.lift_eq c h w
  have hψ:ψ (graphEq a c) = 0:=by simp [ψ,solve_graph]
  change j = ψ
  apply MvPolynomial.ringHom_ext
  · intro x
    simpa [up] using (old (C x)).symm
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [graphEq,map_add,map_mul] at hg hψ
      rw [old,old] at hψ
      exact h.mul_right_inj.mp (add_left_cancel (hg.trans hψ.symm))
    · simpa [up] using (old (MvPolynomial.X i)).symm

def graphPrime (f a c:Jets k 4):Ideal (Jets k 5):=
  sat (up c) (pairIdeal (up f) (graphEq a c))

def graphSection (f a c u:Jets k 4):Ideal (Jets k 5):=
  sat (up c) (tri (up f) (graphEq a c) (up u))

/-- The contraction of the unsimplified graph equations agrees with
substitution into the localized four-variable ring, before reduction. -/
private theorem graph_contract (f a c:Jets k 4) :
    graphPrime f a c = ((Ideal.span {f}).map (base c)).comap (solve a c):=by
  let L:=Localization.Away (up c)
  let i:=algebraMap (Jets k 5) L
  let J:=pairIdeal (up f) (graphEq a c)
  let T:= (Ideal.span {f}).map (base c)
  have hc:IsUnit (solve a c (up c)):=by
    rw [solve,plug_up]
    exact IsLocalization.Away.algebraMap_isUnit c
  have hsub:J ≤ T.comap (solve a c):=by
    rw [show J = Ideal.span {up f} ⊔ Ideal.span {graphEq a c} from rfl,
      sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    change solve a c (up f) ∈ T ∧ solve a c (graphEq a c) ∈ T
    rw [solve_graph,solve,plug_up]
    exact ⟨Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self f),T.zero_mem⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨n,hn⟩:=mem_sat.mp hx
    have he:solve a c (up c ^ n * x) ∈ T:=hsub hn
    rw [map_mul,map_pow] at he
    exact (T.unit_mul_mem_iff_mem (hc.pow n)).mp he
  · let j:= (Ideal.Quotient.mk (J.map i)).comp i
    have unit:IsUnit (j (up c)):=
      (IsLocalization.Away.algebraMap_isUnit (S:=L) (up c)).map (Ideal.Quotient.mk _)
    have kill (x:Jets k 5) (hx:x ∈ J):j x = 0:=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i hx)
    let ψ:Localization.Away c →+* (L ⧸ J.map i):=
      IsLocalization.Away.lift c (g:=j.comp up) unit
    have e:j = ψ.comp (solve a c):=
      factor_graph _ _ j unit (kill _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have ht:T ≤ RingHom.ker ψ:=by
      rw [show T = (Ideal.span {f}).map (base c) from rfl,Ideal.map_le_iff_le_comap,
        Ideal.span_singleton_le_iff_mem]
      change ψ (base c f) = 0
      rw [show ψ (base c f) = j (up f) from IsLocalization.Away.lift_eq c unit f]
      exact kill _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    intro x hx
    change i x ∈ J.map i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change j x = 0
    rw [e]
    exact RingHom.mem_ker.mp (ht hx)

theorem graph_prime {f c:Jets k 4} (a:Jets k 4) (hf:Prime f)
    (hc:c ∉ Ideal.span {f}): (graphPrime f a c).IsPrime:=by
  rw [graph_contract]
  letI:=prime_away ((Ideal.span_singleton_prime hf.ne_zero).mpr hf) hc
  exact Ideal.comap_isPrime _ _

theorem graph_up {f c:Jets k 4} (a u:Jets k 4) (hf:Prime f)
    (hc:c ∉ Ideal.span {f}):up u ∈ graphPrime f a c ↔ u ∈ Ideal.span {f}:=by
  rw [graph_contract]
  change solve a c (up u) ∈ (Ideal.span {f}).map (base c) ↔ _
  rw [solve,plug_up]
  exact ⟨fun hu => sat_le ((Ideal.span_singleton_prime hf.ne_zero).mpr hf) hc le_rfl hu,
    Ideal.mem_map_of_mem _⟩

/-- The unique minimal component on the linear graph open. -/
theorem graph_minimal {f c:Jets k 4} (a:Jets k 4) (hf:Prime f)
    (hc:c ∉ Ideal.span {f}) :
    (pairIdeal (up f) (graphEq a c)).IsMinimalPrime (graphPrime f a c):=by
  have h:=graph_prime a hf hc
  refine (minimal_sat (d:=up c) (fun e => hc ((graph_up a c hf hc).mp e))).mp ?_
  exact ⟨⟨h,le_rfl⟩,fun _ hQ _ => hQ.2⟩

theorem pair_height {n:ℕ} {f g:Jets k n} (hf:Prime f) (hg:g ∉ Ideal.span {f})
    {P:Ideal (Jets k n)} (h: (pairIdeal f g).IsMinimalPrime P):P.height = 2:=by
  letI:=h.isPrime
  letI:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hlt:Ideal.span {f} < P:=lt_of_le_not_ge (le_sup_left.trans h.le)
    (fun e => hg (e (h.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)))))
  have hne: (Ideal.span {f}) ≠ ⊥ :=by
    intro e
    exact hf.ne_zero (Ideal.mem_bot.mp (e ▸ Ideal.mem_span_singleton_self f))
  have h₁:1 ≤ (Ideal.span {f}).height:=by
    have hl:=Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)
    simpa [Ideal.height_bot] using hl
  have h₂:2 ≤ P.height:= (show (2:ℕ∞) = 1+1 from rfl).le.trans
    ((add_le_add h₁ (le_refl 1)).trans (by
      simpa [add_comm] using Ideal.height_add_one_le_of_lt_of_isPrime hlt))
  rw [pairIdeal_eq] at h
  have hc: ({f,g}:Set (Jets k n)).ncard ≤ 2:=
    (Set.ncard_insert_le _ _).trans (by simp)
  exact le_antisymm ((Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) h).trans
    (by exact_mod_cast hc)) h₂

theorem graph_height {f c:Jets k 4} (a:Jets k 4) (hf:Prime f)
    (hc:c ∉ Ideal.span {f}): (graphPrime f a c).height = 2:=
  pair_height (up_prime hf) (proper_graph a hc) (graph_minimal a hf hc)

/-- Primitive graph section has the expected height and the same local
length as the original triple at every surviving minimal prime. -/
theorem section_height {f c u:Jets k 4} (a:Jets k 4) (hf:Prime f)
    (hc:c ∉ Ideal.span {f}) (hu:u ∉ Ideal.span {f})
    {P:Ideal (Jets k 5)} (h: (graphSection f a c u).IsMinimalPrime P) :
    P.height = 3 ∧ up c ∉ P ∧ (tri (up f) (graphEq a c) (up u)).IsMinimalPrime P ∧
    cycleWeight (graphSection f a c u) P = cycleWeight (tri (up f) (graphEq a c) (up u)) P:=by
  letI:=h.isPrime
  letI:=graph_prime a hf hc
  have hd:up c ∉ P:=sat_minimal_avoids h
  have hm:= (minimal_sat (I:=tri (up f) (graphEq a c) (up u)) hd).mp h
  refine ⟨?_,hd,hm,sat_cycle h.isPrime hd⟩
  have hlt:graphPrime f a c < P:=by
    refine lt_of_le_not_ge (sat_le h.isPrime hd (le_sup_left.trans hm.le)) ?_
    intro he
    exact hu ((graph_up a u hf hc).mp
      (he (hm.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (up u))))))
  have low:=Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [graph_height a hf hc] at low
  have he:tri (up f) (graphEq a c) (up u) =
      Ideal.span {up f,graphEq a c,up u}:=by
    rw [tri,pairIdeal_eq,← Ideal.span_union]
    congr 1
    ext
    simp [or_assoc,or_left_comm,or_comm]
  rw [he] at hm
  have hcard: ({up f,graphEq a c,up u}:Set (Jets k 5)).ncard ≤ 3:=
    (Set.ncard_insert_le _ _).trans (by
      have h' : ({graphEq a c,up u}:Set (Jets k 5)).ncard ≤ 2:=
        (Set.ncard_insert_le _ _).trans (by simp)
      omega)
  exact le_antisymm ((Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) hm).trans
    (by exact_mod_cast hcard)) low

private theorem lead_flip (v a b c:Caps 3) {r:ℝ} (h:TripleLead v a b c five.vol r) :
    TripleLead v b a c five.vol r:=by
  have e (t:Caps 3):sq five.vol t b a = sq five.vol t a b:=by
    unfold sq
    rw [add_right_comm t b a,add_comm (five.vol (t+a))]
  unfold TripleLead at *
  simpa only [cube,e] using h

/-- The triple calculation with the original order of the two graph
slots in the price. The order is exchanged only in the rank comparison. -/
theorem graph_triple_at {b j power extra:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (hj' :j ≤ 3*b) (hb' :b ≤ extra)
    {f a c u:Jets k 4} (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (hu:u ∉ Ideal.span {f})
    (hF:up f ∈ five.box k (firstCap b j))
    (hG:graphEq a c ∈ five.box k (graphCap b j))
    (hU:up u ∈ five.box k (lo power extra)) :
    Upper (five.along k (graphDirection b j) (graphDirection_pos hb hj))
      (graphSection f a c u) 2
      (pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) (lo power extra)):=by
  let L:=Localization.Away (up c)
  let i:=algebraMap (Jets k 5) L
  let ι:=IsScalarTower.toAlgHom k (Jets k 5) L
  have hcn:up c ≠ 0:=up_ne (fun he => hc (he.symm ▸ (Ideal.span {f}).zero_mem))
  letI:IsDomain L:=IsLocalization.Away.isDomain L hcn
  have inj:Function.Injective i:=
    IsLocalization.Away.algebraMap_injective_of_isLeftRegular
      (show IsLeftRegular (up c) from fun _ _ h => mul_left_cancel₀ hcn h)
  have hfn:i (up f) ≠ 0:= (map_ne_zero_iff i inj).mpr (up_ne hf.ne_zero)
  have hcp:up c ∉ Ideal.span {up f}:=mt (up_mem f c).mp hc
  have hfp:= (Ideal.span_singleton_prime (up_ne hf.ne_zero)).mpr (up_prime hf)
  have hi: (Ideal.span {i (up f)}).IsPrime:=by
    have hm:=prime_away hfp hcp
    rw [Ideal.map_span,Set.image_singleton] at hm
    exact hm
  have hg:i (graphEq a c) ∉ Ideal.span {i (up f)}:=by
    intro he
    apply proper_graph a hc
    apply sat_le hfp hcp le_rfl
    change i (graphEq a c) ∈ (Ideal.span {up f}).map i
    rw [Ideal.map_span,Set.image_singleton]
    exact he
  have hgn:i (graphEq a c) ≠ 0:=fun e => hg (e.symm ▸ (Ideal.span {i (up f)}).zero_mem)
  have he: (graphPrime f a c).map i = pairIdeal (i (up f)) (i (graphEq a c)):=by
    have hm: (graphPrime f a c).map i = (pairIdeal (up f) (graphEq a c)).map i:=
      IsLocalization.map_under (Submonoid.powers (up c)) L _
    rw [hm,pairIdeal,pairIdeal,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
      Set.image_singleton,Set.image_singleton]
  have hpp: (pairIdeal (i (up f)) (i (graphEq a c))).IsPrime:=by
    rw [← he]
    exact prime_away (graph_prime a hf hc) (fun h => hc ((graph_up a c hf hc).mp h))
  have hpu:i (up u) ∉ pairIdeal (i (up f)) (i (graphEq a c)):=by
    rw [← he]
    intro h
    have hs:up u ∈ sat (up c) (graphPrime f a c):=h
    exact hu ((graph_up a u hf hc).mp
      (sat_le (graph_prime a hf hc) (fun h => hc ((graph_up a c hf hc).mp h)) le_rfl hs))
  have eq:graphSection f a c u =
      pull ι (tri (ι (graphEq a c)) (ι (up f)) (ι (up u))):=by
    unfold graphSection sat pull tri
    rw [pairIdeal_swap (ι (graphEq a c))]
    simp only [pairIdeal,Ideal.map_sup,Ideal.map_span,Set.image_singleton] <;> rfl
  rw [eq]
  have hr:=RegularMod.of_prime hi hg
  have hs:=RegularMod.of_prime hpp hpu
  rw [pairIdeal_swap] at hs
  have hv:Feasible (graphDirection b j):=by change 1 ≤ b-1; omega
  have ha:Feasible (firstCap b j):=Nat.zero_le _
  have hg' :Feasible (graphCap b j):=show 1 ≤ b by omega
  have hl:Feasible (lo power extra):=Nat.zero_le _
  exact triple_upper_explicit ι (graphDirection_pos hb hj) hgn hfn
    (RegularMod.swap_pair hfn hr) hs hG hF hU (lead_flip _ _ _ _ (polar_triple hv ha hg' hl))
    b (arbitrary_comparison k power extra (by omega) hb hj hj' hb')

theorem graph_triple_upper {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (hj' :j ≤ 3*b) (hb' :b ≤ 144458876)
    {f a c u:Jets k 4} (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (hu:u ∉ Ideal.span {f})
    (hF:up f ∈ five.box k (firstCap b j))
    (hG:graphEq a c ∈ five.box k (graphCap b j))
    (hU:up u ∈ five.box k lowerCap) :
    Upper (five.along k (graphDirection b j) (graphDirection_pos hb hj))
      (graphSection f a c u) 2
      (pol5Third (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap):=
  graph_triple_at (power:=29447501) (extra:=144458876) hb hj hj' hb' hf hc hu hF hG hU


end
end Koala6979.Proof04
