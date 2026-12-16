import ProximityPrize.SubmissionLower.Link14Fresh

/-! Affine dimension on the actual graph. A saturated prime of the
lower row need not stay prime after extending coefficients. We compare
heights before adjoining the fifth coordinate, then take a principal
cut on the cylinder. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open MvPolynomial
open K1_13 (Row)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant)
open K1_13_6_3 (CoeffIdeal dimension freshImage)
open Proof04 (up rowMap slope)
open Koala6978.Jet4.AlgGeo (map_rename_castSucc_isPrime comap_map_rename_castSucc)
open Koala6978.Jet4.Subcase2b (genToGeo height_comap_genToGeo_eq)
open Solve14 (lifted derived graph openCoord)
open scoped Classical

section Dimensions
variable {k:Type} [Field k] {n:ℕ} {P Q:Ideal (Part23.Jets k n)}

theorem ht_finite (hp:P.IsPrime):P.height ≠ ⊤ :=by
  have h: (P.height:WithBot ℕ∞) ≤ ringKrullDim (Part23.Jets k n):=by
    have eq:P.height = Order.height (⟨P,hp⟩:PrimeSpectrum (Part23.Jets k n)):=
      PrimeSpectrum.height_eq_orderHeight ⟨P,hp⟩
    rw [eq]
    exact Order.height_le_krullDim (a:= (⟨P,hp⟩:PrimeSpectrum (Part23.Jets k n)))
  have dim:ringKrullDim (Part23.Jets k n) = ((n:ℕ∞):WithBot ℕ∞):=by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    simp
  rw [dim] at h
  intro ht
  rw [ht] at h
  exact ENat.top_ne_natCast n (le_antisymm (WithBot.coe_le_coe.mp h) le_top)

/-- A predecessor along a maximal chain, as in the five-dimensional
height argument of Step2Descent. This version works over both fields. -/
private theorem below (hp:P.IsPrime) {d:ℕ} (he:P.height = ↑(d+1:ℕ)) :
    ∃ Q:Ideal (Part23.Jets k n),Q.IsPrime ∧ Q.height = d ∧
      ∃ x ∉ Q,(Q ⊔ Ideal.span {x}).IsMinimalPrime P:=by
  letI:=hp
  obtain ⟨s,last,len⟩:=Ideal.exists_ltSeries_length_eq_height P
  have hl:s.length = d+1:=ENat.natCast_inj.mp (len.trans he)
  let Q:=s.eraseLast.last.asIdeal
  letI hq:Q.IsPrime:=s.eraseLast.last.isPrime
  have hlt:Q < P:=by
    have h:s.eraseLast.last < s.last:=by
      change s ⟨s.length-1,by omega⟩ < s ⟨s.length,Nat.lt_succ_self _⟩
      exact s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have e:s.last = ⟨P,hp⟩:=last
    rw [e] at h
    exact h
  have hle: (d:ℕ∞) ≤ Q.height:=by
    have e:Q.height = Order.height (⟨Q,hq⟩:PrimeSpectrum (Part23.Jets k n)):=
      PrimeSpectrum.height_eq_orderHeight ⟨Q,hq⟩
    rw [e,← show s.eraseLast.length = d by simp [RelSeries.eraseLast_length,hl]]
    exact Order.length_le_height (p:=s.eraseLast) (x:=s.eraseLast.last) le_rfl
  have upper:=Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [he,← ENat.natCast_toNat (ht_finite hq)] at upper
  have bound:Q.height.toNat+1 ≤ d+1:=by exact_mod_cast upper
  have height:Q.height = d:=le_antisymm
    (by rw [← ENat.natCast_toNat (ht_finite hq)]; exact_mod_cast Nat.le_of_succ_le_succ bound) hle
  obtain ⟨x,hx,out⟩:=IsConcreteLE.exists_of_lt hlt
  refine ⟨Q,hq,height,x,out,⟨hp,sup_le hlt.le ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩,?_⟩
  intro J hJ sub
  letI:=hJ.1
  have strict:Q < J:=lt_of_le_not_ge (le_sup_left.trans hJ.2)
    (fun h => out (h (hJ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  have h:=Ideal.height_add_one_le_of_lt_of_isPrime strict
  rw [height] at h
  exact (Ideal.eq_of_le_of_height_le J sub (by rw [he]; exact_mod_cast h)).ge

theorem dimensions (hp:P.IsPrime) (d:ℕ) (h:P.height = d) :
    dimension P + d = n ∧ dimension (P.map up) = dimension P + 1:=by
  induction d generalizing P with
  | zero =>
    letI:=hp
    have e:P = ⊥ :=Ideal.height_eq_zero_iff_eq_bot.mp (by simpa using h)
    simp [e,Ideal.map_bot,dimension,natDegree_affineHilbertPolynomial_bot,Nat.card_fin]
  | succ d ih =>
    obtain ⟨Q,hq,hQ,x,out,minP⟩:=below hp h
    letI:=hq
    letI: (Q.map up).IsPrime:=map_rename_castSucc_isPrime Q
    have hm: ((Q ⊔ Ideal.span {x}).map up).IsMinimalPrime (P.map up):=by
      letI:=hp
      refine ⟨⟨map_rename_castSucc_isPrime P,Ideal.map_mono minP.le⟩,?_⟩
      intro J hJ le
      apply Ideal.map_le_iff_le_comap.mpr
      exact minP.2 ⟨hJ.1.comap up,Ideal.map_le_iff_le_comap.mp hJ.2⟩
        ((Ideal.comap_mono le).trans_eq (comap_map_rename_castSucc P))
    have outside:up x ∉ Q.map up:=fun hx => out
      (show x ∈ Q by rw [← comap_map_rename_castSucc Q]; exact hx)
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at hm
    have old:=principalCut_natDegree_affineHilbertPolynomial_add_one out minP
    have new:=principalCut_natDegree_affineHilbertPolynomial_add_one outside hm
    obtain ⟨h₁,h₂⟩:=ih hq hQ
    unfold dimension at *
    omega

theorem dim_lt (hp:P.IsPrime) (hq:Q.IsPrime) (lt:P < Q) :
    dimension Q < dimension P:=by
  letI:=hp
  letI:=hq
  obtain ⟨x,hx,out⟩:=IsConcreteLE.exists_of_lt lt
  obtain ⟨U,hU,sub⟩:=Ideal.exists_minimalPrimes_le
    (sup_le lt.le ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  exact lt_of_le_of_lt (natDegree_affineHilbertPolynomial_le_of_le sub)
    (Nat.lt_of_succ_le (principalCut_natDegree_affineHilbertPolynomial_add_one out hU).le)

end Dimensions

variable {A:CoeffIdeal} {F:Row 4} {P:Ideal Five}

def shadow (A:CoeffIdeal):= (freshImage A).comap genToGeo

theorem Model.shadow_prime (m:Model F A): (shadow A).IsPrime:=
  (P0_9_6_3.fresh_prime m.ext).comap _

theorem Model.shadow_dim (m:Model F A):dimension ((shadow A).map up) = dimension A + 1:=by
  have h:=P0_9_6_3.fresh_prime m.ext
  let d:= (freshImage A).height.toNat
  have e: (freshImage A).height = d:= (ENat.natCast_toNat (ht_finite h)).symm
  have c:= (dimensions h d e).1
  obtain ⟨a,b⟩:=dimensions m.shadow_prime d ((height_comap_genToGeo_eq h).trans e)
  rw [m.dim] at c
  exact b.trans (congrArg (· + 1) (Nat.add_right_cancel (a.trans c.symm)))

/-- Use a minimal prime under the given mark or branch. The linear
equation is proper and its contraction is exactly the source prime. -/
theorem Model.cone (m:Model F A) (hp:P.IsPrime) (hg:graph F ≤ P)
    (ho:openCoord F ∉ P) (sub:shadow A ≤ P.comap up) :
    ∃ Q ≤ P,Q.IsPrime ∧ graph F ≤ Q ∧ Q.comap up = shadow A ∧ dimension Q = dimension A:=by
  letI:=hp
  letI:=m.shadow_prime
  letI: ((shadow A).map up).IsPrime:=map_rename_castSucc_isPrime _
  have le: (shadow A).map up ⊔ Ideal.span {derived F} ≤ P:=
    sup_le (Ideal.map_le_iff_le_comap.mpr sub)
      ((Ideal.span_singleton_le_iff_mem _).mpr (base_pair hg).2)
  obtain ⟨Q,hq,hsub⟩:=Ideal.exists_minimalPrimes_le le
  have avoid:openCoord F ∉ Q:=fun h => ho (hsub h)
  have ctr:=Solve14.cone_contract m.shadow_prime avoid hq
  have reg:rowMap (slope F) ∉ shadow A:=fun h =>
    avoid ((old_mem _).mpr (by rw [ctr]; exact h))
  have out:derived F ∉ (shadow A).map up:=by
    rw [derived,Proof04.flow_eq]
    exact Crit02.proper_over _ _ _ reg
  have dim:=principalCut_natDegree_affineHilbertPolynomial_add_one out hq
  have e:dimension Q + 1 = dimension A + 1:=dim.trans m.shadow_dim
  refine ⟨Q,hsub,hq.isPrime,Proof04.sat_le hq.isPrime avoid ?_,ctr,Nat.add_right_cancel e⟩
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr
    ((above_mem («Z» :=freshImage A) ctr.symm F).mp m.row)) (le_sup_right.trans hq.le)

def MinimalTail (F:Row 4) (P:Ideal Five):=
  ∀ Q:Ideal Five,Q.IsPrime → Q ≤ P → graph F ≤ Q →
    (∀ i:ℕ,Solve14.testRow F i ∈ Q) → P ≤ Q

theorem stable_model (hp:P.IsPrime) (hg:graph F ≤ P) (ho:openCoord F ∉ P)
    (st:Solve14.Stable (Solve14.vector F) P) (hx:Solve14.testRow F 0 ∈ P)
    (light:K1_13.TrueWeightLE F 30839604) (minP:MinimalTail F P) :
    ∃ A,Model F A ∧ Short A ∧ P.comap up = shadow A ∧ dimension P = dimension A ∧
      ∀ T:Polynomial K1_13.Geom,T.natDegree < K1_13.taylorLength →
        P.comap up ≤ Part26.nativeMark T → K1_13.atJet (separant F) T ≠ 0 →
          K1_13_6_3.coeffPoint T ∈ zeroLocus K1_13.Geom A:=by
  obtain ⟨«Z»,hz,«over»,hf,hs,cut,inv⟩:=chart_branch hp hg ho st hx
  obtain ⟨A,m,short,le,all⟩:=integrate hz hf hs inv cut light
  have sub:shadow A ≤ P.comap up:= (Ideal.comap_mono le).trans_eq «over»
  obtain ⟨Q,hqp,hq,hgq,ctr,dim⟩:=m.cone hp hg ho sub
  have oq:openCoord F ∉ Q:=fun h => ho (hqp h)
  have tail (i:ℕ):Solve14.testRow F i ∈ Q:=by
    rw [test_iff hq hgq oq,ctr]
    change genToGeo (Koala6978.Jet4.Subcase2b.toGen _) ∈ freshImage A
    rw [Koala6978.Jet4.Subcase2b.genToGeo_comp_toGen]
    exact m.tail short i
  have eq:=le_antisymm (minP Q hq hqp hgq tail) hqp
  exact ⟨A,m,short,eq.symm ▸ ctr,eq.symm ▸ dim,fun T hd hT =>
    all T hd (Part25.branch_le_mark «over» (hT.trans_eq (Part26.mark_comap T).symm))⟩

end
end Koala6979.Link14
