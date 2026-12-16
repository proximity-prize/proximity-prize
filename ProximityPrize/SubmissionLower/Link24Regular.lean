import ProximityPrize.SubmissionLower.Link24Size

/-! The regular three-jet factor gives one four-jet surface. A single
rational regular mark makes its scalar extension prime. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Regular87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open MvPolynomial
open K1_13 (Row Geom atJet)
open K1_13_6 (GeoField GeoJets separant toGeneric markIdeal partialFlow
  flowNumerator Invariant)
open Part26 (NativeJets nativeMark extendJets tangent)
open Proof04 (rowMap rowMap_lift rowMap_prime up rest slope)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv coeffDerivRow atJet_liftRow
  totalDeriv_atJet_eq_zero)
open scoped ENat Classical

variable {F:Row 3} {S:Polynomial Geom} {P:Ideal NativeJets}

abbrev row₀ (F:Row 3):=rowMap (liftRow F)
abbrev row₁ (F:Row 3):=rowMap (totalDeriv F)
abbrev pivot (F:Row 3):=rowMap (liftRow (slope F))
def surface (F:Row 3):= (component F).map extendJets

theorem eval_row (R:Row 4) (S:Polynomial Geom) :
    rowMap R ∈ nativeMark S ↔ atJet R S = 0:=by
  let j:=Koala6978.Jet4.polyToGeneric
  have he:MvPolynomial.eval (Part26.nativePoint S) (rowMap R) = j (atJet R S):=by
    rw [Proof04.rowMap,MvPolynomial.eval_map]
    change MvPolynomial.eval₂ j (⇑j ∘ K1_13.jet S) R = _
    rw [← MvPolynomial.eval₂_comp] <;> rfl
  rw [Part26.nativeMark,RingHom.mem_ker,he]
  exact map_eq_zero_iff _ Koala6978.Jet4.polyToGeneric_injective

theorem row_deriv (R:Row 4) (i:Fin 4) :
    pderiv i (rowMap R) = rowMap (pderiv i R):=by
  rw [Proof04.rowMap,pderiv_map]

theorem no_last (x:Row 3):separant (liftRow x) = 0:=by
  apply pderiv_eq_zero_of_notMem_vars
  intro hi
  obtain ⟨i,_,he⟩:=MvPolynomial.mem_vars_rename Fin.castSucc x hi
  exact Fin.castSucc_ne_last i he

theorem linear_form (F:Row 3) :
    totalDeriv F = liftRow (rest F) + liftRow (slope F) * MvPolynomial.X 3:=by
  have inj:Function.Injective (rowMap (n:=4)):=
    MvPolynomial.map_injective _ Koala6978.Jet4.polyToGeneric_injective
  apply inj
  rw [Proof04.flow_eq,map_add,map_mul,rowMap_lift,rowMap_lift]
  exact congrArg (fun t => up (rowMap (rest F)) + up (rowMap (slope F)) * t)
    (MvPolynomial.map_X _ _).symm

theorem sep_flow (F:Row 3):separant (totalDeriv F) = liftRow (slope F):=by
  rw [linear_form,separant,map_add,pderiv_mul,pderiv_X_self,
    show pderiv 3 (liftRow (rest F)) = 0 from no_last _,
    show pderiv 3 (liftRow (slope F)) = 0 from no_last _]
  ring

theorem pivot_eq (F:Row 3):pderiv 3 (row₁ F) = pivot F:=by
  rw [row₁,row_deriv]
  exact congrArg rowMap (sep_flow F)

theorem slope_at (F:Row 3) (S:Polynomial Geom) :
    atJet (slope F) S ≠ 0 ↔ atJet (pderiv 2 F) S ≠ 0:=by
  have hn: ((3:ℕ):Polynomial Geom) ≠ 0:=by
    letI:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
    letI:CharP (Polynomial Geom) K1.p:=
      charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
    intro h
    exact (by decide: ¬ K1.p ∣ 3) ((CharP.cast_eq_zero_iff _ K1.p 3).mp h)
  change atJet (C ((3:ℕ):Polynomial Geom) * pderiv 2 F) S ≠ 0 ↔ _
  unfold atJet
  rw [map_mul,eval_C]
  exact ⟨fun h e => h (by rw [e,mul_zero]),fun h => mul_ne_zero hn h⟩

theorem regular_at (F:Row 3) (S:Polynomial Geom) :
    atJet (separant (totalDeriv F)) S ≠ 0 ↔ atJet (pderiv 2 F) S ≠ 0:=by
  rw [sep_flow,atJet_liftRow,slope_at]

theorem pivot_at (F:Row 3) (S:Polynomial Geom) :
    pivot F ∉ nativeMark S ↔ atJet (pderiv 2 F) S ≠ 0:=by
  rw [pivot,eval_row,atJet_liftRow]
  exact slope_at F S

theorem incidence (hf:atJet F S = 0) (hd:atJet (pderiv 2 F) S ≠ 0) :
    component F ≤ nativeMark S:=by
  change Proof04.sat (pivot F) (equations F) ≤ _
  apply Proof04.sat_le (Part26.nativeMark_maximal S).isPrime ((pivot_at F S).mpr hd)
  rw [equations,Part23.pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem,eval_row,eval_row,atJet_liftRow]
  exact ⟨hf,totalDeriv_atJet_eq_zero hf⟩

theorem transverse (hd:atJet (pderiv 2 F) S ≠ 0) :
    tangent (row₁ F) 2 (row₀ F) ∉ nativeMark S:=by
  have dz:pderiv 3 (row₀ F) = 0:=by
    rw [row₀,row_deriv,show pderiv 3 (liftRow F) = 0 from no_last _,map_zero]
  have dy:pderiv 2 (row₀ F) = rowMap (liftRow (pderiv 2 F)):=by
    rw [row₀,row_deriv]
    exact congrArg rowMap (pderiv_rename (Fin.castSucc_injective 3) (2:Fin 3) F)
  rw [Part26.tangent_apply,dz,mul_zero,sub_zero,pivot_eq,dy]
  apply (Part26.nativeMark_maximal S).isPrime.mul_notMem ((pivot_at F S).mpr hd)
  rw [eval_row,atJet_liftRow]
  exact hd

/-- An extension component under a rational mark contracts to the
original prime. A finite geometric length and flatness suffice. -/
theorem lift_at (hp:P.IsPrime) (hi:P ≤ nativeMark S) :
    ∃ «Z» :Ideal GeoJets,«Z».IsPrime ∧ «Z».comap extendJets = P ∧ «Z» ≤ markIdeal S:=by
  letI: (markIdeal S).IsPrime:=RingHom.ker_isPrime _
  have sub:P.map extendJets ≤ markIdeal S:=by
    rw [Ideal.map_le_iff_le_comap,Part26.mark_comap]
    exact hi
  obtain ⟨«Z»,hz,le⟩:=Ideal.exists_minimalPrimes_le sub
  have ho:P ≤ «Z».comap extendJets:=Ideal.map_le_iff_le_comap.mp hz.le
  have hfin:= (Part23.prime_filtration
    (Part23.four.along GeoField _ (Proof04.direct_pos (by decide:0 < 1) 1))
    (P.map extendJets) ∅ (by simp)).1 «Z» hz
  have ha:=hz.isPrime.comap extendJets
  have hl:=Join14.native_length_le P ha hz.isPrime rfl
  have hm:=Join14.minimal_of_finite ha ho (ne_of_lt (hl.trans_lt (lt_top_iff_ne_top.mpr hfin)))
  exact ⟨«Z»,hz.isPrime,le_antisymm (hm.2 ⟨hp,le_rfl⟩ ho) ho,le⟩

theorem Regular.coprime (h:Regular F):IsRelPrime (row₁ F) (row₀ F):=by
  have prime:Prime (row₀ F):=by
    rw [row₀,rowMap_lift]
    exact Proof04.up_prime (rowMap_prime h.irr h.top)
  apply IsRelPrime.symm
  apply prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rw [← Ideal.mem_span_singleton,row₀,row₁,rowMap_lift,Proof04.flow_eq]
  exact Proof04.proper_graph _ h.proper

/-- One regular incidence rules out a second branch, without choosing
an irreducible factor of the differentiated row. -/
theorem Regular.nonsplit (h:Regular F) (hf:atJet F S = 0)
    (hd:atJet (pderiv 2 F) S ≠ 0): (surface F).IsPrime:=by
  have hi:=incidence hf hd
  have hm: (Ideal.span {row₁ F,row₀ F}).IsMinimalPrime (component F):=by
    rw [Set.pair_comm,← Part23.pairIdeal_eq]
    exact h.minimal
  obtain ⟨«Z»,hz,over,_⟩:=lift_at hm.isPrime hi
  have hs:pderiv 3 (row₁ F) ∉ nativeMark S:=by rw [pivot_eq,pivot_at]; exact hd
  have ha:=transverse hd
  have n:Part26.pairLength (component F) hm.isPrime (row₁ F) (row₀ F) =
      ((1:ℕ):ℕ∞):=by
    change Part24.lengthAt (Ideal.span {row₁ F,row₀ F}) ⟨component F,h.minimal.isPrime⟩ = _
    rw [Set.pair_comm,← Part23.pairIdeal_eq,Nat.cast_one]
    exact h.one
  have hg:row₁ F ∈ component F:=hm.le (Ideal.subset_span (by simp))
  have hq:row₀ F ∈ component F:=hm.le (Ideal.subset_span (by simp))
  rcases Part26.assigned_dichotomy hm h.coprime (fun t => hs (hi t)) n (by decide) 2
      ⟨_,hq,fun t => ha (hi t)⟩ hz over with he | cut
  · rw [surface,he]
    exact hz
  have hsep:pderiv 3 (extendJets (row₁ F)) ∉ markIdeal S:=
    Join14.regular_row ((regular_at F S).mpr hd)
  have bad:= (Join14.cut_at_mark cut over hg hi hsep).1
  rw [Part26.contact,pow_one,sup_eq_left.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr (hi hg))] at bad
  exact (ha bad).elim

theorem over (F:Row 3): (surface F).comap extendJets = component F:=
  le_antisymm (fun _ hx => Part25.mem_of_base_mem (I:=component F) hx) Ideal.le_comap_map

theorem surface_row (F:Row 3) (x:Row 4):toGeneric x ∈ surface F ↔ rowMap x ∈ component F:=by
  rw [← Join14.extend_row,← Ideal.mem_comap,over] <;> rfl

theorem Regular.assigned (h:Regular F) (hf:atJet F S = 0)
    (hd:atJet (pderiv 2 F) S ≠ 0):Part25.Assigned (component F) S:=
  ⟨surface F,h.nonsplit hf hd,over F,Part26.branch_through_mark
    ((over F).trans_le (incidence hf hd))⟩


end
end Koala6979.Link24
