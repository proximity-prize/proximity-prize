import ProximityPrize.SubmissionLower.Solve13Paid

/-! Transfer from a failed open-mark test to an actual coefficient
payment. No assumption about incidence on only one prime is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section

open Finset
open K1 (K)
open K1_13 (Geom Row shape extend atJet taylorLength TrueWeightLE)
open K1_13_6 (GeoJets markIdeal toGeneric separant membershipTest Invariant
  intersectionIdeal cycleLength)
open K1_13_6_3 (dimension SimpleCut freshImage)
open Part19 (Messages6979)
open Part26 (extendJets)
open Proof06 (Surface Pair mult components point test flow Stable Survivor Lift)
open Proof07 (Word Scalar)
open Koala6978.Jet4.Subcase2b (toGen genToGeo genToGeo_comp_toGen)
open Koala6978.Jet4.Subcase2bSing (LocalCube79 integrate_local_cube79)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open scoped Classical ENat

variable {w:Word} {Γ:Finset K} {s:Scalar} {P:Surface}
  {«Z» W:Ideal GeoJets} {F G Q:Row 4} {a:K}

/-- Exactly the physical hypotheses needed at the integration step. -/
structure Ready (F Q:Row 4):Prop where
  pair:Pair (toGen F) (toGen Q)
  ir:Irreducible F
  light:TrueWeightLE F 2130706432
  weight:TrueWeightLE Q 5000000000

theorem Ready.proper (r:Ready F Q): ¬ F ∣ Q:=by
  intro hd
  exact r.pair.irred.not_isUnit (r.pair.proper (dvd_refl _) (map_dvd toGen hd))

theorem map_pair (F Q:Row 4) :
    (Ideal.span {toGen F,toGen Q}).map extendJets = intersectionIdeal F Q:=by
  rw [Join14.extend_span]
  exact congrArg₂ (fun x y:GeoJets => Ideal.span {x,y})
    (genToGeo_comp_toGen F) (genToGeo_comp_toGen Q)

/-- A new surface found by integration gives a prime from the original
pair list, even if it is different from the initial one. -/
theorem Ready.comap (r:Ready F Q) (hz: (intersectionIdeal F Q).IsMinimalPrime «Z») :
    «Z».comap extendJets ∈ components (toGen F) (toGen Q):=by
  let J:=Ideal.span {toGen F,toGen Q}
  have hle:J.map extendJets ≤ «Z» := (map_pair F Q).le.trans hz.le
  have hp:=hz.isPrime.comap extendJets
  have hn:=Join14.native_length_le J hp hz.isPrime rfl
  have h0:extendJets (toGen F) ≠ 0:=fun e =>
    r.pair.irred.ne_zero (Koala6978.Jet4.Subcase2b.genToGeo_injective
      (e.trans (map_zero genToGeo).symm))
  have eq:=Join14.extend_span (toGen F) (toGen Q)
  have h' : (Ideal.span {extendJets (toGen F),extendJets (toGen Q)}).IsMinimalPrime «Z» :=by
    rw [← eq,map_pair]
    exact hz
  have hg:=K1_13_6_1_2_1.proof _ _ «Z» h' h0
    (Join14.extend_rel r.pair.irred.ne_zero r.pair.proper)
  unfold J at hn
  rw [eq] at hn
  exact Ideal.mem_minimalPrimesFinset.mpr
    (Join14.minimal_of_finite hp (Ideal.map_le_iff_le_comap.mp hle)
      (ne_of_lt ((hn.trans hg).trans_lt (ENat.natCast_lt_top _))))

theorem over_inv (st:Stable (flow (toGen F)) (W.comap extendJets)) :
    Invariant F W:=by
  have row (x:Row 4):toGeneric x ∈ W ↔ toGen x ∈ W.comap extendJets:=by
    change toGeneric x ∈ W ↔ genToGeo (toGen x) ∈ W
    rw [genToGeo_comp_toGen]
  intro x hx
  apply (row _).mpr
  rw [← Proof06.flow_toGen]
  exact st _ ((row _).mp hx)

/-- The heavy row is integrated at the prime of the trajectory, which
can have larger height than the prime at which n was measured. -/
theorem local_cube (r:Ready F Q) (hp: (Ideal.span {toGen F,toGen Q}).IsMinimalPrime P)
    (hn:3 ≤ mult (toGen F) (toGen Q) P)
    (hw:W.IsPrime) (le:P ≤ W.comap extendJets)
    (hs:toGeneric (separant F) ∉ W):LocalCube79 W F Q:=by
  obtain ⟨d,b,hd,ord⟩:=pair_contact r.pair hp hw le (sep_out hs) hn
  exact ⟨d,b,hd,Ideal.pow_right_mono le 3 ord⟩

/-- The secondary relation is a disjunction. In the second alternative
the integrated curve covers every regular mark of its contraction. -/
def routed (s:Scalar) (F G Q:Row 4) (P:Surface) (a:K):Prop:=
  (∃ T ∈ components (toGen G) (toGen Q),T ≤ point s a ∧ onSurface s T a) ∨
    curveHit F s P a

theorem integrated_route
    (hshort: (s a).natDegree < taylorLength)
    (r:Ready G Q) (hp: (Ideal.span {toGen G,toGen Q}).IsMinimalPrime P)
    (light:TrueWeightLE F 2130706432) (hf:toGen F ∈ P)
    (weight:TrueWeightLE Q 2130706432 ∨
      (F = G ∧ 3 ≤ mult (toGen G) (toGen Q) P))
    (z:Lift P «Z») (eq:P.map extendJets = «Z»)
    (st:Stable (flow (toGen F)) P)
    (hw:W.IsPrime) (hzw: «Z» ≤ W)
    (hit:W ≤ markIdeal (extend (s a))) (reg:atJet (separant F) (extend (s a)) ≠ 0)
    (testW:toGeneric (membershipTest F) ∈ W)
    (inv:Invariant F W) (caseW:W = «Z» ∨ SimpleCut F «Z» W) :
    routed s F G Q P a:=by
  have hs:toGeneric (separant F) ∉ W:=
    fun h => reg (K1_13_6_1.mem_markIdeal.mp (hit h))
  have row:=Part26.lift_minimal hp z.prime z.over
  rw [map_pair] at row
  have hF:toGeneric F ∈ W:=hzw ((z.row_mem F).mpr hf)
  have hG:toGeneric G ∈ W:=hzw (row.le (Ideal.subset_span (by simp)))
  have hQ:toGeneric Q ∈ W:=hzw (row.le (Ideal.subset_span (by simp)))
  have sub:P ≤ W.comap extendJets:=z.over.ge.trans (Ideal.comap_mono hzw)
  have cube:TrueWeightLE Q 2130706432 ∨
      (TrueWeightLE Q 5000000000 ∧ LocalCube79 W G Q):=by
    rcases weight with hq | ⟨he,hn⟩
    · exact Or.inl hq
    · exact Or.inr ⟨r.weight,local_cube r hp hn hw sub (by rwa [← he])⟩
  obtain ⟨A,ha,hx,bir,hd,lo,up,fA,sA,all⟩:=integrate_local_cube79
    (F:=F) (q_a:=G) (q_b:=Q) (H:=F) hw r.light cube
    light hG hQ hF hs hF hs testW inv
  have hf:=P0_9_6_3.fresh_prime hx
  letI: (freshImage A).IsPrime:=hf
  obtain ⟨T,ht,hle⟩:=Ideal.exists_minimalPrimes_le lo
  have dt:dimension T = 2:=Koala6978.Jet4.Descent.surface_dimension_77 r.ir r.proper ht
  have dz:dimension «Z» = 2:=Koala6978.Jet4.Descent.surface_dimension_77 r.ir r.proper row
  have hwmark:W.comap extendJets ≤ point s a:=
    (Ideal.comap_mono hit).trans_eq (Part26.mark_comap _)
  by_cases hsame:T = freshImage A
  · subst T
    refine Or.inl ⟨_,r.comap ht,(Ideal.comap_mono up).trans hwmark,F,
      A,⟨ha,hx,bir,hd.symm.trans dt,dt,fA,sA⟩,rfl,?_⟩
    exact all (extend (s a)) (by rw [Polynomial.natDegree_map]; exact hshort) hit reg
  have dl:dimension (freshImage A) < dimension T:=
    P0_9_6_3.dim_lt_of_prime_lt ht.isPrime hf (lt_of_le_of_ne hle hsame)
  have du:dimension W ≤ dimension (freshImage A):=
    MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le up
  rcases caseW with eqW | cut
  · rw [eqW] at du
    omega
  have dw:dimension W = 1:=by
    letI: «Z».IsPrime:=z.prime
    have len:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one
      cut.proper cut.minimal
    change dimension W + 1 = dimension «Z» at len
    omega
  have eA:freshImage A = W:=by
    by_contra ne
    have hl:=P0_9_6_3.dim_lt_of_prime_lt hf hw (lt_of_le_of_ne up ne)
    omega
  have dA:dimension (freshImage A) = 1:=by rw [eA,dw]
  obtain ⟨hmin,hl,_⟩:=Proof06.simple_native z eq st cut hs
  have cost:cycleWeight (sectionIdeal P F) (W.comap extendJets) = 1:=by
    unfold cycleWeight
    rw [dite_eq_left hmin.isPrime]
    change (Proof06.localLength (P ⊔ Ideal.span {test F}) (W.comap extendJets)
      hmin.isPrime).toNat = 1
    rw [hl] <;> rfl
  have proper:test F ∉ P:=fun h => cut.proper ((z.row_mem _).mpr h)
  refine Or.inr ⟨proper,W.comap extendJets,hmin,cost,?_,hwmark⟩
  refine ⟨A,⟨ha,hx,bir,hd.symm.trans dA,dA,fA,sA⟩,by rw [eA],?_⟩
  intro c hc inc hc'
  exact all (extend (s c)) (by rw [Polynomial.natDegree_map]; exact hc)
    (Part26.branch_through_mark inc) hc'

theorem open_or_routed (hm:Messages6979 w Γ s) (ha:a ∈ Γ)
    (r:Ready G Q) (hp: (Ideal.span {toGen G,toGen Q}).IsMinimalPrime P)
    (light:TrueWeightLE F 2130706432) (hf:toGen F ∈ P)
    (weight:TrueWeightLE Q 2130706432 ∨
      (F = G ∧ 3 ≤ mult (toGen G) (toGen Q) P))
    (z:Lift P «Z») (eq:P.map extendJets = «Z») (st:Stable (flow (toGen F)) P)
    (hit:P ≤ point s a) (reg:atJet (separant F) (extend (s a)) ≠ 0) :
    Proof07.OpenMark F «Z» (extend (s a)) ∨ routed s F G Q P a:=by
  have hz: «Z» ≤ markIdeal (extend (s a)):=
    Part26.branch_through_mark (z.over.le.trans hit)
  have inv:=Proof06.stable_chart z hf st (f:=F) (u:=1) (one_mul _).symm
  by_cases mem:toGeneric (membershipTest F) ∈ «Z»
  · exact Or.inr (integrated_route (short hm a ha) r hp light hf weight z eq st z.prime le_rfl
      hz reg mem inv (Or.inl rfl))
  by_cases hex: ∃ W:Ideal GeoJets,SimpleCut F «Z» W ∧ W ≤ markIdeal (extend (s a))
  · obtain ⟨W,cut,hW⟩:=hex
    have hs:toGeneric (separant F) ∉ W:=
      fun h => reg (K1_13_6_1.mem_markIdeal.mp (hW h))
    have stable:= (Proof06.simple_native z eq st cut hs).2.2
    exact Or.inr (integrated_route (short hm a ha) r hp light hf weight z eq st cut.minimal.isPrime
      (le_sup_left.trans cut.minimal.le) hW reg
      (cut.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      (over_inv stable) (Or.inr cut))
  exact Or.inl ⟨(z.row_mem F).mpr hf,inv,hz,reg,mem,fun W h l => hex ⟨W,h,l⟩⟩


end
end Koala6979.Solve13
