import ProximityPrize.SubmissionLower.DdZZ6ou4c

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

/-! The embedding is the one verified at the 70.29 source pin in qHvCGFa.
Here the jet width, total degree and multiplicity are those of the wider donor. -/

namespace Koala7000.WiderDonor
open i4 P5_8_2 Finset MvPolynomial
open scoped Pointwise BigOperators
noncomputable section

def wider : i4.Source := ⟨5210, 7100, 2287, 1143, aH1 7100 2287 1143⟩

def activeDegree (q : ℕ) : ℕ := min q 2287
def shift (u : ℕ) : ℤ := (u : ℤ) - 2287
def flags (q u : ℕ) : P5_8_2.Flags :=
  ![(0,-shift u),((activeDegree q:ℤ)-1143,2*(activeDegree q:ℤ)-2287),
    (0,5210-(q:ℤ)-shift u)]
private abbrev F := ZMod i4.p
private abbrev lK := MvPolynomial (Fin 3) F
local instance : Fact (Nat.Prime i4.p) := ⟨KoalaBear.is_prime⟩
local notation "V" => (MvPolynomial.X (R:=F) : Fin 3 → lK)
open qHvCGFa (Exp ex ex_zero ex_one ex_two ex_eta Ac rowExp bYa colExp_injective target)

def sourceMap (q:ℕ) :lK →ₗ[F] lK :=
 (LinearMap.mulLeft F (V 0^(q - activeDegree q))).comp (bqh 0).toLinearMap
private def b6v :lK →ₐ[F] lK:=aeval ![V 0+V 1,V 1,V 2]
private theorem inverseP_comp:b6v.comp (bqh 0)=AlgHom.id F lK:= by
 apply MvPolynomial.algHom_ext
 intro i
 fin_cases i <;> simp [b6v,bqh]
theorem source_injective (q:ℕ) :Function.Injective (sourceMap q) := by
 have hP:Function.Injective (bqh 0) :=
  (show Function.LeftInverse b6v (bqh 0) from
    fun f=>AlgHom.congr_fun inverseP_comp f).injective
 intro f g h
 apply hP
 exact mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero (R:=F) (0:Fin 3))) h
private def swapEnds :Equiv.Perm (Fin 3) :=Equiv.swap 0 2
private theorem flagQ: (rename (R:=F) swapEnds).comp (bqh 0)=bqh 1 := by
 have h0:swapEnds 0=2 := by decide
 have h1 :swapEnds 1=1 := by decide
 have h2 :swapEnds 2=0:= by decide
 apply MvPolynomial.algHom_ext
 intro i
 fin_cases i <;> simp [bqh,h0,h1,h2]
private theorem flagO:target.comp (bqh 0)=bqh 2 := by
 apply MvPolynomial.algHom_ext
 intro i
 fin_cases i <;> simp [target,bqh]
 ring
private theorem flag_test {q u:ℕ} (f :planeSpace (activeDegree q) (flags q u))
  (i:Fin 3) {e :Exp} (he :e∈(bqh i f.val).support) :
  ((flags q u i).1≤(e 1 :ℤ)+e 2) ∧
    ((flags q u i).2≤(e 1 :ℤ)+2*e 2) := by
 have hh:f.val∈flagSpace i (flags q u i) :=
  ((Submodule.mem_iInf _).mp f.property.2) i
 exact (AddMonoidAlgebra.mem_supported.mp hh) he
private theorem P_support {q u:ℕ} (f :planeSpace (activeDegree q) (flags q u))
   {e :Exp} (he :e∈(bqh 0 f.val).support) :
   e 0+e 1+e 2=activeDegree q∧e 2≤1143∧e 1+2*e 2≤2287 ∧
     0≤shift u+(e 1 :ℤ)+2*e 2 := by
 have hf :f.val.IsHomogeneous (activeDegree q) :=f.property.1
 have hX (i:Fin 3) :=isHomogeneous_X F i
 have hP: (bqh 0 f.val).IsHomogeneous (activeDegree q) := by
   have h:=hf.aeval (![V 0-V 1,V 1,V 2] :Fin 3→lK)
     (fun i=> by fin_cases i <;> first | exact (hX 0).sub (hX 1) | exact hX _)
   simpa [bqh] using h
 have hd:=hP (MvPolynomial.mem_support_iff.mp he)
 change e.weight (fun _:Fin 3=>1)=activeDegree q at hd
 rw [← Finsupp.degree_eq_weight_one,Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd
 have hp:=(flag_test f 0 he).2
 change -shift u≤(e 1 :ℤ)+2*e 2 at hp
 have hswap:e.mapDomain swapEnds=ex (e 2) (e 1) (e 0) := by
   have hw (i:Fin 3) :=Finsupp.mapDomain_apply_of_injective swapEnds.injective e i
   have h0:swapEnds 0=2 := by decide
   have h1 :swapEnds 1=1 := by decide
   have h2 :swapEnds 2=0:= by decide
   ext i
   fin_cases i
   · change (e.mapDomain swapEnds) 0=e 2
     simpa only [h2] using hw 2
   · change (e.mapDomain swapEnds) 1=e 1
     simpa only [h1] using hw 1
   · change (e.mapDomain swapEnds) 2=e 0
     simpa only [h0] using hw 0
 have heQ:e.mapDomain swapEnds∈(bqh 1 f.val).support := by
   rw [MvPolynomial.mem_support_iff,← flagQ,AlgHom.comp_apply,coeff_rename_mapDomain _ swapEnds.injective]
   exact MvPolynomial.mem_support_iff.mp he
 have hq:=flag_test f 1 heQ
 rw [hswap] at hq
 change (activeDegree q:ℤ)-1143≤(e 1 :ℤ)+e 0 ∧
   2*(activeDegree q:ℤ) - 2287≤(e 1 :ℤ)+2*e 0 at hq
 exact ⟨hd,by omega,by omega,by omega⟩
private theorem source_indices {q u:ℕ}
   (f :planeSpace (activeDegree q) (flags q u)) {e :Exp}
   (he :e∈(sourceMap q f.val).support) :
   (bYa e).q=q∧(bYa e).c≤1143∧(bYa e).v≤2287 ∧
     0≤shift u+((bYa e).v :ℤ) := by
 classical
 change e∈(V 0^(q - activeDegree q)*bqh 0 f.val).support at he
 let a0:=Finsupp.single (0:Fin 3) (q - activeDegree q)
 have hn:=MvPolynomial.mem_support_iff.mp he
 rw [MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul',one_mul] at hn
 change (if a0≤e then (bqh 0 f.val).coeff (e-a0) else 0)≠0 at hn
 have ha :a0≤e := by
   by_contra hnle
   exact hn (ite_eq_right hnle)
 have hb:e-a0∈(bqh 0 f.val).support :=
   MvPolynomial.mem_support_iff.mpr (by simpa only [ite_eq_left ha] using hn)
 obtain ⟨hd,ht,hi,hl⟩:=P_support f hb
 have hdeg:activeDegree q≤q:=min_le_left _ _
 have heq :a0+(e-a0)=e :=add_tsub_cancel_of_le ha
 rw [← heq]
 have h0:a0 0=q - activeDegree q:= by simp [a0]
 have h1 :a0 1=0:= by simp [a0]
 have h2 :a0 2=0:= by simp [a0]
 simp only [Jet.q,Jet.v,Jet.a,Jet.b,Jet.c,bYa,Finsupp.add_apply ,
   h0,h1,h2,zero_add,Nat.cast_add ,Nat.cast_mul,Nat.cast_ofNat]
 exact ⟨by omega,ht,hi,by omega⟩
theorem apx (s :Source) {B J C q u:ℕ} (hE :s.E=aH1 B J C)
  (hB:J≤B) (hJC:2*C≤J) (hJ:2287≤J) (hC:1143≤C) (hq:q≤B)
  (f :planeSpace (activeDegree q) (flags q u)) {e :Exp}
  (he :e∈(sourceMap q f.val).support) :
  bYa e∈aTf s q (shift u) := by
 have hs :=source_indices f he
 refine mem_filter.mpr ⟨?_,hs.1,hs.2.2.2⟩
 rw [hE]
 exact (b8U hB hJC _).mpr ⟨hs.1.trans_le hq,hs.2.2.1.trans hJ,hs.2.1.trans hC⟩
theorem target_order {q u:ℕ} (f :planeSpace (activeDegree q) (flags q u))
  {e :Exp} (he :e∈(target (sourceMap q f.val)).support) :
  5210-(q:ℤ) - shift u≤(e 1 :ℤ)+2*e 2 := by
 classical
 change e∈(target (V 0^(q - activeDegree q)*bqh 0 f.val)).support at he
 rw [map_mul,← AlgHom.comp_apply,flagO] at he
 have hs :=MvPolynomial.support_mul (target (V 0^(q - activeDegree q))) (bqh 2 f.val) he
 obtain ⟨a,_,b,hb,rfl⟩:=Finset.mem_add.mp hs
 have h:=(flag_test f 2 hb).2
 change 5210-(q:ℤ) - shift u≤(b 1 :ℤ)+2*b 2 at h
 simp only [Finsupp.add_apply ,Nat.cast_add]
 omega

private abbrev EL (s :Source) (q u:ℕ) := ↥(aTf s q (shift u))
private abbrev dG (s :Source) (q u:ℕ) := ↥(aCq s.m q (shift u))
private abbrev Forms (q u:ℕ) := ↥(planeSpace (activeDegree q) (flags q u))
private def vector (s :Source) (q u:ℕ) :Forms q u →ₗ[F] (EL s q u→F) :=
 LinearMap.pi fun j=>(MvPolynomial.lcoeff F (Ac j.val)).comp
  ((sourceMap q).comp (planeSpace (activeDegree q) (flags q u)).subtype)
variable {s :Source} {B J C q u:ℕ} (hE :s.E=aH1 B J C)
 (hB:J≤B) (hJC:2*C≤J) (hJ:2287≤J) (hC:1143≤C) (hq:q≤B)
include hE hB hJC hJ hC hq in
private theorem Uj (f :Forms q u) :
   sourceMap q f.val = ∑ j:EL s q u,monomial (Ac j.val) (vector s q u f j) := by
 classical
 let p:=sourceMap q f.val
 apply MvPolynomial.ext
 intro e
 change p.coeff e=(∑ j:EL s q u,monomial (Ac j.val) (p.coeff (Ac j.val))).coeff e
 simp_rw [coeff_sum,coeff_monomial]
 by_cases he :e∈p.support
 · let j:EL s q u:=⟨bYa e,apx s hE hB hJC hJ hC hq f he⟩
   have hj:Ac j.val=e :=ex_eta e
   rw [sum_eq_single j]
   · simp [hj]
   · intro k _ hkj
     exact ite_eq_right (fun hk=>hkj (Subtype.ext (colExp_injective (hk.trans hj.symm))))
   · simp
 · have hz :=MvPolynomial.notMem_support_iff.mp he
   rw [hz]
   symm
   apply sum_eq_zero
   intro j _
   split
   · rename_i hj
     rwa [hj]
   · rfl
include hE hB hJC hJ hC hq in
private theorem vector_injective :
  Function.Injective (vector s q u) := by
 intro f g h
 apply Subtype.ext
 apply source_injective q
 rw [Uj hE hB hJC hJ hC hq f,Uj hE hB hJC hJ hC hq g,h]
private theorem bvo (r :dG s q u) :
  shift u+(q:ℤ)+((rowExp r.val) 1 :ℤ)+2*((rowExp r.val) 2 :ℕ)<(s.m:ℤ) := by
 obtain ⟨hm,_,hr⟩:=mem_filter.mp r.property
 have hq:r.val.q=q:= by
  rcases r with ⟨⟨c,b,a⟩,_⟩
  simp only [mem_sigma,mem_range,mem_singleton] at hm
  simp only [Jet.q,Jet.a,Jet.b,Jet.c]
  omega
 change shift u+(r.val.v :ℤ)+3*(r.val.a :ℤ)<(s.m:ℤ) at hr
 simp only [rowExp,ex_one,ex_two]
 simp only [Jet.q] at hq
 simp only [Jet.v,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hr
 omega
include hE hB hJC hJ hC hq in
private theorem in_kernel (hm:s.m=5210) (f :Forms q u) :
   vector s q u f∈(GU s q (shift u)).mulVecLin.ker := by
 classical
 apply LinearMap.mem_ker.mpr
 funext r
 have hz : (target (sourceMap q f.val)).coeff (rowExp r.val)=0 :=
   MvPolynomial.notMem_support_iff.mp (fun hs=> by
     have ho:=target_order f hs
     have hr :=bvo r
     omega)
 rw [Uj hE hB hJC hJ hC hq f,map_sum] at hz
 simp_rw [coeff_sum,qHvCGFa.target_entry] at hz
 change (∑ j:EL s q u,alu r.val j.val*vector s q u f j)=0
 simpa only [mul_comm (alu r.val _)] using hz
include hE hB hJC hJ hC hq in
private theorem bound (hm:s.m=5210) :
   (GU s q (shift u)).rank+Module.finrank F (Forms q u) ≤
     (aTf s q (shift u)).card:= by
 classical
 let M:=GU s q (shift u)
 let inject :=(vector s q u).codRestrict M.mulVecLin.ker (in_kernel hE hB hJC hJ hC hq hm)
 have hi:Function.Injective inject :=
   fun _ _ h=>vector_injective hE hB hJC hJ hC hq (congrArg Subtype.val h)
 have hle :=LinearMap.finrank_le_finrank_of_injective hi
 have hdim:=M.mulVecLin.finrank_range_add_finrank_ker
 rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hdim
 exact (Nat.add_le_add_left hle M.rank).trans_eq hdim

theorem rank_plus_dimensions {q u : ℕ} (hq : q ≤ 7100) :
    (GU wider q (shift u)).rank +
      Module.finrank F (planeSpace (activeDegree q) (flags q u)) ≤
    (aTf wider q (shift u)).card := by
  exact bound (s := wider) (B := 7100) (J := 2287) (C := 1143) (q := q) (u := u)
    rfl (by decide) (by decide) le_rfl le_rfl hq rfl

end
end Koala7000.WiderDonor
