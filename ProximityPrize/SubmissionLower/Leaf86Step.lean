import ProximityPrize.SubmissionLower.Leaf86Span
namespace Research6966.Leaf86.Step
open Polynomial Finset Module
open PadeRank (Plane box mem_box imageAllowance)
open Pade (Row totalJet totalJet_le totalJet_mul)
set_option maxSynthPendingDepth 16
open scoped Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
variable {K:Type*} [Field K]

-- These restricted evaluation and rank calculations follow PadeRank.
private def restriction (A B:K[X]) (j:ℕ) : Plane K →ₗ[K] K[X] where
  toFun Q:= ∑ i∈range j,Q.coeff i*B^i*A^(j-1-i)
  map_add' := by intro P Q;simp [add_mul,sum_add_distrib]
  map_smul' := by intro r P;simp [Finset.smul_sum]

private theorem restriction_eq (A B:K[X]) {Q:Plane K} {j:ℕ} (hj:Q.natDegree<j) :
    restriction A B j Q=TerminalProjection.cleared A B Q (j-1) := by
  rw [TerminalProjection.cleared,Q.sum_over_range' (fun _=>by simp) j hj]
  rfl

private theorem mem_quotient_box {G:Row K} (gp:G.primitive) {Q:Plane K} {b j:ℕ}
    (mem:G.polynomial*Q∈box K b j) : Q∈box K (b-G.graphDegree) (j-1) := by
  by_cases z:Q=0
  · rw [z];exact (box ..).zero_mem
  obtain ⟨first,second⟩ := (mem_box (mul_ne_zero (G.polynomial_ne gp) z)).mp mem
  rw [totalJet_mul (G.polynomial_ne gp) z,G.total_polynomial gp] at first
  rw [natDegree_mul (G.polynomial_ne gp) z,G.slope_degree gp] at second
  exact (mem_box z).mpr ⟨by omega,by omega⟩

private theorem effective_slope {Q:Plane K} {b j:ℕ} (bp:0<b) (jp:0<j) (h:Q∈box K b j) :
    Q.natDegree < min b j := by
  by_cases z:Q=0
  · simp only [z,natDegree_zero];exact lt_min bp jp
  have ⟨bt,sj⟩ := (mem_box z).mp h
  have ne:Q.coeff Q.natDegree≠0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr z
  have le:=(totalJet_le Q _).mp le_rfl Q.natDegree (Q.coeff Q.natDegree).natDegree
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
  exact lt_min (by omega) sj

private theorem divisible_dimension (U:Submodule K K[X]) (D:K[X]) (dn:D≠0) (length:ℕ)
    (div:∀P∈U,D∣P) (cap:∀P∈U,P≠0 → P.natDegree<length) :
    finrank K U≤length-D.natDegree := by
  let T:=U.comap (Algebra.lmul K K[X] D)
  let mult:T→ₗ[K]U:=((Algebra.lmul K K[X] D).comp T.subtype).codRestrict U (fun q=>q.property)
  have bij:Function.Bijective mult := by
    constructor
    · intro x y eq;exact Subtype.ext (mul_left_cancel₀ dn (congrArg Subtype.val eq))
    · intro p
      obtain ⟨q,eq⟩:=div p.val p.property
      exact ⟨⟨q,by change D*q∈U;rw [←eq];exact p.property⟩,Subtype.ext eq.symm⟩
  let L:=length-D.natDegree
  have sub:T≤degreeLT K L := by
    intro q hq
    by_cases zero:q=0
    · rw [zero];exact (degreeLT K L).zero_mem
    have paid:=cap (D*q) hq (mul_ne_zero dn zero)
    rw [natDegree_mul dn zero] at paid
    apply (mem_degreeLT).mpr
    rw [degree_eq_natDegree zero,Nat.cast_lt]
    dsimp [L];omega
  rw [←(LinearEquiv.ofBijective mult bij).finrank_eq]
  apply (Submodule.finrank_mono sub).trans
  have eq:finrank K (degreeLT K L)=L := by simpa using (degreeLTEquiv K L).finrank_eq
  exact eq.le

private theorem restricted_range {G:Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (graph:∀ y∈ys,G.err v y=0) (b j k:ℕ) (bp:0<b) (jp:0<j)
    (V:Submodule K (Plane K)) (sub:V≤box K b j)
    (contact:∀ (Q:Plane K),Q∈V → ∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k) :
    finrank K ((restriction G.a G.b (min b j)).domRestrict V).range ≤ imageAllowance b j G.graphDegree ys.card k := by
  classical
  let p:V→ₗ[K] K[X]:=(restriction G.a G.b (min b j)).comp V.subtype
  let d:K[X]:=(∏ y∈ys,(Polynomial.X-C y))^k
  have nz:d≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr (fun y _=>X_sub_C_ne_zero y))
  have dn:d.natDegree=ys.card*k := by
    dsimp [d];rw [natDegree_pow,natDegree_prod _ _ (fun y _=>X_sub_C_ne_zero y)]
    simp [Nat.mul_comm]
  let n:=b+(G.graphDegree-1)*min (b-1) (j-1)
  change finrank K p.range≤n-ys.card*k
  rw [←dn]
  apply divisible_dimension p.range d nz n
  · rintro _ ⟨Q,rfl⟩
    have fit:=effective_slope bp jp (sub Q.property)
    change d∣restriction G.a G.b (min b j) Q.val
    rw [restriction_eq G.a G.b fit]
    apply TerminalProjection.all_sheets G.a G.b _ ys v _ k (by omega)
    intro y hy
    have hit:=sub_eq_zero.mp (graph y hy)
    have regular:G.a.eval y≠0 := by
      intro zero
      change G.a.eval y*v y=G.b.eval y at hit
      obtain ⟨l,w,bz⟩:=gp.2
      have test:=congrArg (eval y) bz
      simp [←hit,zero] at test
    exact ⟨regular,hit,contact Q.val Q.property y hy⟩
  · rintro _ ⟨Q,rfl⟩ pn
    have qn:Q.val≠0:=by intro z;apply pn;change restriction G.a G.b (min b j) Q.val=0;rw [z,map_zero]
    obtain ⟨bt,sj⟩ := (mem_box qn).mp (sub Q.property)
    have fit := effective_slope bp jp (sub Q.property)
    change (restriction G.a G.b (min b j) Q.val).natDegree<n
    rw [restriction_eq G.a G.b fit]
    have width:=TerminalProjection.ordinate_width G.a G.b Q.val ((min b j)-1) G.graphDegree (b-1)
      (by omega) (by unfold Row.graphDegree;omega) (by unfold Row.graphDegree;omega)
      (le_max_right ..) (fun i hi=>by
        have ne:=mem_support_iff.mp hi
        have bh:=(totalJet_le Q.val _).mp le_rfl i (Q.val.coeff i).natDegree
          (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
        omega)
    dsimp [n];rw [show min (b-1) (j-1)=min b j-1 by omega];omega



open K1_14 (FX Seeds Jet)
open K1_14_1 (jetConstant)
open K1_14_3 (SeedField SeedClosure fibreRow seedGeneric)
open PadeNativeQuotient (axis axis_le Native)
open PadeBankRank (fibre slots slot_count seed_in_slots)
private abbrev E := SeedClosure
private abbrev f := algebraMap SeedField E
set_option maxSynthPendingDepth 32
set_option backward.isDefEq.respectTransparency false

private def cap (P:Seeds[X]) (z:Fin 2) (u:ℕ) := ∀ i, (P.coeff i).degreeOf z ≤ u

private theorem cap_mul {P Q:Seeds[X]} {z:Fin 2} {u v:ℕ} (hp:cap P z u) (hq:cap Q z v) :
    cap (P*Q) z (u+v) := by
  intro i
  rw [coeff_mul]
  refine (MvPolynomial.degreeOf_sum_le z _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le z _ _).trans (Nat.add_le_add (hp _) (hq _))

private theorem cap_pow {P:Seeds[X]} {z:Fin 2} {u:ℕ} (hp:cap P z u) (i:ℕ) :
    cap (P^i) z (i*u) := by
  induction i with
  | zero =>
    intro j
    by_cases h:j=0 <;> simp [coeff_one,h]
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    exact cap_mul ih hp

private def integral (P Q:Jet) (j:ℕ) :=
  ∑ i∈range j,Q.coeff i * (-(P.coeff 0))^i * (P.coeff 1)^(j-1-i)

private theorem integral_cap (P Q:Jet) (j:ℕ) (z:Fin 2) :
    cap (integral P Q j) z (axis Q z+(j-1)*axis P z) := by
  have co (H:Jet) (l:ℕ) : cap (H.coeff l) z (axis H z) :=
    (axis_le H z _).mp le_rfl l
  have neg : cap (-(P.coeff 0)) z (axis P z) := by
    intro i
    simpa only [coeff_neg,MvPolynomial.degreeOf_neg] using co P 0 i
  intro l
  unfold integral
  change MvPolynomial.degreeOf z (Polynomial.lcoeff Seeds l (∑ i∈range j, _)) ≤ _
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le z _ _).trans (Finset.sup_le fun i hi=>?_ )
  have eq:i+(j-1-i)=j-1:=Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))
  have h:=cap_mul (cap_mul (co Q i) (cap_pow neg i)) (cap_pow (co P 1) (j-1-i)) l
  rwa [Nat.add_assoc,← Nat.add_mul,eq] at h

private theorem integral_map {G:Pade.Row SeedField} (N:Native G) (Q:Jet) (j:ℕ) :
    (integral N.poly Q j).map seedGeneric =
    C N.scalar^(j-1) * restriction (G.map f).a (G.map f).b j (fibreRow Q) := by
  have cf (R:Jet) (i:ℕ) : (R.coeff i).map seedGeneric=(fibreRow R).coeff i := by
    simp [fibreRow,coeff_map]
  have a:(N.poly.coeff 1).map seedGeneric=C N.scalar*(G.map f).a := by
    rw [cf,N.eq]
    simp [Pade.Row.polynomial,jetConstant,coeff_C_mul,coeff_C]
  have b: (-N.poly.coeff 0).map seedGeneric=C N.scalar*(G.map f).b := by
    rw [Polynomial.map_neg,cf,N.eq]
    simp [Pade.Row.polynomial,jetConstant]
  change (mapRingHom seedGeneric) (∑ i∈range j,_) = C N.scalar^(j-1) * ∑ i∈range j,_
  rw [map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,a,b,cf,mul_pow]
  have eq:i+(j-1-i)=j-1:=Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))
  have ee:(C N.scalar:E[X])^(j-1)=(C N.scalar)^i*(C N.scalar)^(j-1-i):=by
    rw [←pow_add,eq]
  rw [ee]
  ring


private theorem scaled_slots {G:Pade.Row SeedField} (N:Native G) (Q:Jet) (m:ℕ)
    (U:Fin 2→ℕ) (le:∀ z,axis Q z+(m-1)*axis N.poly z≤U z) (i:ℕ) :
    ((N.scalar^(m-1)) • restriction (G.map f).a (G.map f).b m (fibreRow Q)).coeff i ∈ slots U := by
  rw [←C_mul',map_pow,←integral_map,coeff_map]
  change algebraMap SeedField E (algebraMap Seeds SeedField _) ∈ _
  rw [←IsScalarTower.algebraMap_apply]
  exact seed_in_slots (fun z=>(integral_cap N.poly Q m z i).trans (le z))

theorem peel {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (b j k:ℕ) (bp:0<b) (jp:0<j)
    (ys:Finset E) (v:E→E) (hits:∀ y∈ys,(G.map f).err v y=0)
    (V:Submodule FX Jet) [FiniteDimensional FX V]
    (sub:genericSpan V ≤ box E b j)
    (contact:∀ Q∈genericSpan V,∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k)
    (U:Fin 2→ℕ)
    (width:∀Q∈V,Q≠0→∀ z,axis Q z+(j-1)*axis N.poly z≤U z) :
    ∃ T:Submodule FX Jet, (∀Q∈T,N.poly*Q∈V) ∧
      finrank FX V ≤ (b+(G.graphDegree-1)*(j-1)-ys.card*k)*KoalaRect.area U + finrank FX T := by
  classical
  let m:=min b j
  let cut:=restriction (G.map f).a (G.map f).b m
  let H:=genericSpan V
  have : FiniteDimensional E H := Submodule.finiteDimensional_of_le sub
  let cutH:=cut.domRestrict H
  let lift:V→ₗ[FX]H:=(fibre.comp V.subtype).codRestrict (H.restrictScalars FX)
    (fun x=>Submodule.subset_span ⟨x.val,x.property,rfl⟩)
  let r:V→ₗ[FX]cutH.range:=(N.scalar^(m-1)) • ((cutH.rangeRestrict.restrictScalars FX).comp lift)
  have read (x:V): ((r x).val:E[X]) = (N.scalar^(m-1)) • cut (fibreRow x.val) := rfl
  have dim:finrank FX r.range ≤ (b+(G.graphDegree-1)*(j-1)-ys.card*k)*KoalaRect.area U := by
    let L:E[X] →ₗ[E](ℕ→E) := LinearMap.pi (fun i=>Polynomial.lcoeff E i)
    have inj:Function.Injective L := by
      intro P Q h
      ext i
      exact congrFun h i
    have slots_mem (x:r.range) (i:ℕ) : L (x.val.val) i ∈ slots U := by
      obtain ⟨Q,hq⟩:=x.property
      rw [←hq,read]
      by_cases nz:Q.val=0
      · simp [nz,fibreRow]
      apply scaled_slots
      intro z
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.sub_le_sub_right (min_le_right b j) 1)) _).trans (width _ Q.property nz z)
    have lim:=BoundaryRank.slots_times_rank (slots U) _ cutH.range r.range rfl
      (L.comp cutH.range.subtype) r.range.subtype (inj.comp Subtype.val_injective) Subtype.val_injective slots_mem
    have rr:=restricted_range ((G.primitive_map f).mpr gp) ys v hits b j k bp jp H sub contact
    rw [Pade.Row.degree_map] at rr
    exact lim.trans (Nat.mul_le_mul (rr.trans (Nat.sub_le_sub_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (min_le_right _ _)) _) _)) (slot_count U))
  let mult:=Algebra.lmul FX Jet N.poly
  let S:=r.ker.map V.subtype
  let T:=S.comap mult
  have inj:Function.Injective mult:=fun _ _ h=>mul_left_cancel₀ N.primitive.ne_zero h
  have dvd (P:Jet) (mem:P∈S):N.poly∣P := by
    obtain ⟨x,hx,rfl⟩:=mem
    have empty:r x=0 := hx
    have zero:=read x
    rw [empty] at zero
    have van:cut (fibreRow x.val)=0 :=
      (smul_eq_zero.mp zero.symm).resolve_left (pow_ne_zero _ N.nonzero)
    have hj:=effective_slope bp jp (sub (Submodule.subset_span ⟨x.val,x.property,rfl⟩))
    have pr:=(G.primitive_map f).mpr gp
    rw [←pow_one N.poly]
    apply N.divides
    rw [pow_one]
    by_contra nd
    apply TerminalProjection.nonzero_of_avoids _ _ _ (m-1)
      (Nat.le_sub_one_of_lt hj) pr.1 ((G.map f).polynomial_primitive pr) nd
    rw [←restriction_eq _ _ hj]
    exact van
  have rest:T.map mult = S := by
    refine le_antisymm (Submodule.map_comap_le ..) ?_
    intro P hP
    obtain ⟨Q,eq⟩:=dvd P hP
    exact ⟨Q,show N.poly*Q∈S by rwa [←eq],eq.symm⟩
  have eq:finrank FX r.ker = finrank FX T := by
    have u:= (Submodule.equivMapOfInjective mult inj T).finrank_eq
    rw [rest] at u
    exact (Submodule.equivMapOfInjective V.subtype V.subtype_injective r.ker).finrank_eq.trans u.symm
  refine ⟨T,?_,?_⟩
  · intro Q mem
    change N.poly*Q∈S at mem
    obtain ⟨x,_,ex⟩:=mem
    rw [←ex]
    exact x.property
  rw [←eq,←LinearMap.finrank_range_add_finrank_ker r]
  exact Nat.add_le_add_right dim _
end
end Research6966.Leaf86.Step
