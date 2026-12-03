import ProximityPrize.SubmissionLower.DdZCUPQZb
import ProximityPrize.SubmissionLower.DdZ1iXjHc
import ProximityPrize.SubmissionLower.DdA3
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.GroupTheory.CosetCover
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Valuation.AlgebraInstances
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.LocalSubring
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.Finset.PairwiseIntersection
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Sym.NatCard
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Topology.Algebra.MvPolynomial
import ProximityPrize.SubmissionLower.RingHomShortcuts
import ProximityPrize.SubmissionLower.HighCore82258Pairs
set_option Elab.async false

-- merge9 module DdZZ6ou4c
section Merged_DdZZ6ou4c

section ZMerged_DdZW31ykd
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming DFunLike.congr_fun→lJ,Finset.sum_eq_zero→lI,Function.Injective→mD,Int.toNat_of_nonneg→lV,P5_8_2.offset→c9,ite_eq_left→nq,ite_eq_right→lz,max_eq_left→nI,qxVnKgd.region→aU,qxVnKgd.score→cy
section
set_option autoImplicit true
namespace qHvCGFa
open i4 P5_8_2 Finset MvPolynomial
noncomputable section
local notation "V" => (MvPolynomial.X (R:=F) :Fin 3→lK)
private theorem monomial_ex (a b c:ℕ) (z :F) :
  monomial (ex a b c) z=C z*(V 0^a*V 1^b*V 2^c) := by
 rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_three]
 simp only [ex_zero,ex_one,ex_two,mul_assoc]
private theorem target_expansion (a b c:ℕ) (z :F) :
    target (monomial (ex a b c) z) =
      ∑ h∈range (a+1),∑ j∈range (a-h+1),
        monomial (ex (b+j) (c+(a-h-j)) h)
          (z*((-1 :F)^(a-h-j)*(a.choose h:F)*((a-h).choose j:F))) := by
  classical
  rw [monomial_ex]
  simp only [target,map_mul,map_pow,aeval_C,algebraMap_eq,aeval_X]
  change C z*((V 2+V 0-V 1)^a*V 0^b*V 1^c)= _
  have hsum: (V 2+V 0-V 1 :lK)=V 2+(V 0 + -V 1) := by ring
  rw [hsum,add_pow (V 2 :lK) (V 0 + -V 1)]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [add_pow (V 0:lK) (-V 1)]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [monomial_ex,neg_pow]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
  ring
theorem target_entry (row col:Jet) (z :F) :
    (target (monomial (Ac col) z)).coeff (rowExp row)=z*alu row col:= by
  classical
  let P:Prop :=col.b≤ row.b∧col.c≤ row.c ∧
    row.a+(row.b-col.b)+(row.c-col.c)=col.a
  have hexp (h j:ℕ) (hh:h≤ col.a) (hj:j≤ col.a-h) :
      ex (col.b+j) (col.c+(col.a-h-j)) h=rowExp row ↔
        P∧h=row.a∧j=row.b-col.b:= by
    have hcoords :ex (col.b+j) (col.c+(col.a-h-j)) h=rowExp row ↔
        col.b+j=row.b∧col.c+(col.a-h-j)=row.c∧h=row.a := by
      constructor
      · intro he
        exact ⟨lJ he 0,lJ he 1,lJ he 2⟩
      · rintro ⟨h₀,h₁,h₂⟩
        rw [h₀,h₁,h₂,rowExp]
    rw [hcoords]
    dsimp only [P]
    omega
  rw [Ac,target_expansion]
  simp_rw [coeff_sum,coeff_monomial]
  by_cases hp:P
  · obtain ⟨hb,hc,ha⟩:=hp
    have hh:row.a≤ col.a := by omega
    have hj:row.b-col.b≤ col.a-row.a := by omega
    rw [sum_eq_single_of_mem row.a (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem (row.b-col.b) (mem_range.mpr (by omega))]
      · rw [nq  ((hexp _ _ hh hj).2 ⟨⟨hb,hc,ha⟩,rfl,rfl⟩),alu,
          nq  ⟨hb,hc,ha⟩,show col.a-row.a-(row.b-col.b)=row.c-col.c by omega]
      · intro j hmem hne
        exact lz  (fun he=>hne ((hexp _ _ hh (Nat.lt_succ_iff.mp (mem_range.mp hmem))).1 he).2.2)
    · intro h hmem hne
      apply lI
      intro j hjmem
      exact lz (fun he=>hne ((hexp _ _ (Nat.lt_succ_iff.mp (mem_range.mp hmem))
        (Nat.lt_succ_iff.mp (mem_range.mp hjmem))).1 he).2.1)
  · rw [alu,lz hp,mul_zero]
    apply lI
    intro h hh
    apply lI
    intro j hj
    exact lz (fun he=>hp ((hexp _ _ (Nat.lt_succ_iff.mp (mem_range.mp hh))
      (Nat.lt_succ_iff.mp (mem_range.mp hj))).1 he).1)
end
end qHvCGFa
end
section
set_option autoImplicit true
namespace qHvCGFa
open i4 P5_8_2 Finset MvPolynomial
noncomputable section
local instance :Fact (Nat.Prime i4.p) :=⟨KoalaBear.is_prime⟩
private abbrev EL (s :Source) (q u:ℕ) := ↥(aTf s q (c9 u))
private abbrev dG (s :Source) (q u:ℕ) := ↥(aCq s.m q (c9 u))
private abbrev Forms (q u:ℕ) := ↥(planeSpace (deg q) (initialFlags q u))
private def vector (s :Source) (q u:ℕ) :Forms q u →ₗ[F] (EL s q u→F) :=
 LinearMap.pi fun j=>(lcoeff F (Ac j.val)).comp
  ((source q).comp (planeSpace (deg q) (initialFlags q u)).subtype)
variable {s :Source} {B J C q u:ℕ} (hE :s.E=aH1 B J C)
 (hB:J≤B) (hJC:2*C≤J) (hJ:1959≤J) (hC:979≤C) (hq:q≤B)
include hE hB hJC hJ hC hq in
private theorem Uj (f :Forms q u) :
   source q f.val = ∑ j:EL s q u,monomial (Ac j.val) (vector s q u f j) := by
 classical
 let p:=source q f.val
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
     exact lz (fun hk=>hkj (Subtype.ext (colExp_injective (hk.trans hj.symm))))
   · simp
 · have hz :=MvPolynomial.notMem_support_iff.mp he
   rw [hz]
   symm
   apply lI
   intro j _
   split
   · rename_i hj
     rwa [hj]
   · rfl
include hE hB hJC hJ hC hq in
private theorem vector_injective :
  mD (vector s q u) := by
 intro f g h
 apply Subtype.ext
 apply source_injective q
 rw [Uj hE hB hJC hJ hC hq f,Uj hE hB hJC hJ hC hq g,h]
private theorem bvo (r :dG s q u) :
  c9 u+(q:ℤ)+((rowExp r.val) 1 :ℤ)+2*((rowExp r.val) 2 :ℕ)<(s.m:ℤ) := by
 obtain ⟨hm,_,hr⟩:=mem_filter.mp r.property
 have hq:r.val.q=q:= by
  rcases r with ⟨⟨c,b,a⟩,_⟩
  simp only [mem_sigma,mem_range,mem_singleton] at hm
  simp only [Jet.q,Jet.a,Jet.b,Jet.c]
  omega
 change c9 u+(r.val.v :ℤ)+3*(r.val.a :ℤ)<(s.m:ℤ) at hr
 simp only [rowExp,ex_one,ex_two]
 simp only [Jet.q] at hq
 simp only [Jet.v,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hr
 omega
include hE hB hJC hJ hC hq in
private theorem in_kernel (hm:s.m=4600) (f :Forms q u) :
   vector s q u f∈(GU s q (c9 u)).mulVecLin.ker := by
 classical
 apply LinearMap.mem_ker.mpr
 funext r
 have hz : (target (source q f.val)).coeff (rowExp r.val)=0 :=
   MvPolynomial.notMem_support_iff.mp (fun hs=> by
     have ho:=target_order f hs
     have hr :=bvo r
     omega)
 rw [Uj hE hB hJC hJ hC hq f,map_sum] at hz
 simp_rw [coeff_sum,target_entry] at hz
 change (∑ j:EL s q u,alu r.val j.val*vector s q u f j)=0
 simpa only [mul_comm (alu r.val _)] using hz
include hE hB hJC hJ hC hq in
private theorem bound (hm:s.m=4600) :
   (GU s q (c9 u)).rank+Module.finrank F (Forms q u) ≤
     (aTf s q (c9 u)).card:= by
 classical
 let M:=GU s q (c9 u)
 let inject :=(vector s q u).codRestrict M.mulVecLin.ker (in_kernel hE hB hJC hJ hC hq hm)
 have hi:mD inject :=
   fun _ _ h=>vector_injective hE hB hJC hJ hC hq (congrArg Subtype.val h)
 have hle :=LinearMap.finrank_le_finrank_of_injective hi
 have hdim:=M.mulVecLin.finrank_range_add_finrank_ker
 rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hdim
 exact (Nat.add_le_add_left hle M.rank).trans_eq hdim
theorem proof :P5_8_2.c1 := by
 intro q hq u _
 exact bound (s :=P5_8.bo8) (B:=6251) (J:=1959) (C:=979) (q:=q) (u:=u)
  rfl (by decide) (by decide) le_rfl le_rfl (Nat.lt_succ_iff.mp hq) rfl
end
end qHvCGFa
end
section
set_option autoImplicit true
namespace qxVnKgd
open P5_8_2 Finset
set_option maxRecDepth 1024
abbrev Block :=Σ _:ℕ,ℕ
private def qO (i:Fin 7) (x :Cell) :ℤ×ℤ :=
 let p:=x.1
 let o:=x.2
 match i.val with
 | 0=>(p,o)
 | 1=>(p,2*p-o)
 | 2 | 5=>(4600+o-p,p)
 | 3 | 4=>(4600+p-o,o)
 | _=>(4600+2*o-p,p-o)
private def tag (q o:ℤ) :ℕ :=
 let p:=q+o-4600
 if q<1959 then (if o≤q then 0 else 1)
 else if p≤0 then 2
 else if 2*p+o≤3919 then (if p+2*o≤3919 then 3 else 5)
 else (if p+2*o≤3919 then 4 else 6)
private def inverse (i:Fin 7) (q o:ℤ) :Cell :=
 let p:=q+o-4600
 match i.val with
 | 0=>⟨q,o⟩
 | 1=>⟨q,2*q-o⟩
 | 2 | 5=>⟨o,p⟩
 | 3 | 4=>⟨p,o⟩
 | _=>⟨p+o,p⟩
private theorem DN (i:Fin 7) (x :Cell) (hx :x∈aU i) :
  let q:=(qO i x).1
  let o:=(qO i x).2
  0≤q∧q≤6251∧1≤o∧o≤6559-q ∧
    tag q o=i.val∧inverse i q o=x := by
 obtain ⟨p,o⟩:=x
 fin_cases i <;>
  simp only [aU,mem_sigma,mem_Icc] at hx <;>
  simp [qO,tag,inverse,Sigma.mk.injEq] <;>
  (obtain ⟨⟨_,_⟩,_,_⟩:=hx
   repeat' first | split | constructor
   all_goals omega)
private def blockOf (q o:ℤ) :Block :=⟨q.toNat,(6559-q-o).toNat⟩
private theorem blockOf_coords {q o:ℤ} (hq:0≤q) (hu:o≤6559-q) :
  ((blockOf q o).1 :ℤ)=q∧P (blockOf q o).2=q+o-4600 ∧
    O (blockOf q o).1 (blockOf q o).2=o:= by
 simp only [blockOf,P,O,lV hq,
  lV (by omega :0≤6559-q-o),true_and]
 constructor <;> omega
private def value (b:Block) :ℤ:=m5 b.1 b.2 (pick b.1 b.2)
private theorem lowAt {q o:ℤ} (hq:0≤q) (hq' : q<1959)
  (ho:o≤6559-q) (hp:q+o≤4600) (he :max 0 (o-q)≤q) :
  let e :=max 0 (o-q)
  low q (q-e) (o-2*e)≤value (blockOf q o) := by
 obtain ⟨hq₁,hp₁,ho₁⟩:=blockOf_coords hq ho
 have hsmall: (blockOf q o).1<1959:= by omega
 have hh: ((o-q).toNat :ℤ)=max 0 (o-q) := by omega
 have h:=low_le (u:=(blockOf q o).2) (e :=((o-q).toNat :ℤ))
  hsmall (by omega) (by omega) (by omega)
 simp only [Int.toNat_natCast] at h
 rw [hq₁,ho₁,hh] at h
 simpa only [value,pick,nq hsmall,ho₁,hq₁] using h
private theorem highAt {p o:ℤ} (hq:1959≤4600+p-o) (hp:p≤1959)
  (hn:A p o+A o p≤979) :
  high p o (A p o) (A o p)≤value (blockOf (4600+p-o) o) := by
 obtain ⟨hq₁,hp₁,ho₁⟩:=blockOf_coords (by omega :0≤4600+p-o)
  (by omega :o≤6559-(4600+p-o))
 have hp₂:P (blockOf (4600+p-o) o).2=p:= by omega
 have hlarge :1959≤(blockOf (4600+p-o) o).1 := by omega
 have h:=high_le (u:=(blockOf (4600+p-o) o).2) hlarge
  (le_max_left _ _:0≤A p o) (le_max_left _ _:0≤A o p) hn
 rw [hp₂,ho₁] at h
 simpa only [value,pick,lz (not_lt_of_ge hlarge),ho₁,hp₂,A] using h
private theorem score_le (i:Fin 7) (x :Cell) (hx :x∈aU i) :
   cy i x≤value (blockOf (qO i x).1 (qO i x).2) := by
 obtain ⟨p,o⟩:=x
 fin_cases i <;> simp only [aU,mem_sigma,mem_Icc] at hx <;>
   (obtain ⟨⟨hp₁,hp₂⟩,ho₁,ho₂⟩:=hx) <;> dsimp [cy ,qO]
 · have h:=lowAt (q:=p) (o:=o) (by omega) (by omega) (by omega) (by omega) (by omega)
   simpa only [nI  (by omega :o-p≤0),sub_zero,mul_zero] using h
 · have h:=lowAt (q:=p) (o:=2*p-o) (by omega) (by omega) (by omega) (by omega) (by omega)
   rw [max_eq_right (by omega :0≤2*p-o-p)] at h
   dsimp only at h
   rwa [show p-(2*p-o-p)=o by ring,show 2*p-o-2*(2*p-o-p)=o by ring] at h
 · have h₁:A o p=0:=max_eq_left (by omega)
   have h₂:A p o=0:=nI  (by omega)
   have h:=highAt (p:=o) (o:=p) (by omega) (by omega) (by omega)
   simpa [h₁,h₂,high,H_nonpos ho₂] using h
 · have h₁:A p o=0:=max_eq_left (by omega)
   have h₂:A o p=0:=nI  (by omega)
   have h:=highAt (p:=p) (o:=o) (by omega) (by omega) (by omega)
   simpa only [h₁,h₂] using h
 · have h₁:A p o=2*p+o-3919:=max_eq_right (by omega)
   have h₂:A o p=0:=nI  (by omega)
   have h:=highAt (p:=p) (o:=o) (by omega) (by omega) (by omega)
   simpa only [h₁,h₂] using h
 · have h₁:A p o=2*p+o-3919:=max_eq_right (by omega)
   have h₂:A o p=0:=nI  (by omega)
   have h:=highAt (p:=o) (o:=p) (by omega) (by omega) (by omega)
   change high p o (2*p+o-3919) 0≤value (blockOf (4600+o-p) p)
   rwa [high_swap o p,h₁,h₂] at h
 · have h₁:A o (p-o)=2*o+(p-o)-3919:=max_eq_right (by omega)
   have h₂:A (p-o) o=2*(p-o)+o-3919:=max_eq_right (by omega)
   have h:=highAt (p:=o) (o:=p-o) (by omega) (by omega) (by omega)
   rw [h₁,h₂,high_both hp₂,show 4600+o-(p-o)=4600+2*o-p by ring] at h
   exact h
private def embed (i:Fin 7) (x :Cell) :Block :=
 blockOf (qO i x).1 (qO i x).2
private theorem embed_inj (i j:Fin 7) (x y :Cell) (hi:x∈aU i) (hj:y∈aU j)
  (h:embed i x=embed j y) : (⟨i,x⟩:Σ _:Fin 7,Cell)=⟨j,y⟩:= by
 obtain ⟨hi₁,_,_,hi₄,hi₅,hi₆⟩:=DN i x hi
 obtain ⟨hj₁,_,_,hj₄,hj₅,hj₆⟩:=DN j y hj
 have hx :=blockOf_coords hi₁ hi₄
 have hy :=blockOf_coords hj₁ hj₄
 change blockOf (qO i x).1 (qO i x).2=blockOf (qO j y).1 (qO j y).2 at h
 have hq:=hx.1.symm.trans ((congrArg (fun b:Block=>(b.1 :ℤ)) h).trans hy.1)
 have ho:=hx.2.2.symm.trans ((congrArg (fun b:Block=>O b.1 b.2) h).trans hy.2.2)
 rw [hq,ho,hj₅] at hi₅
 have hij:i=j:=Fin.ext hi₅.symm
 subst j
 rw [hq,ho,hj₆] at hi₆
 subst y
 rfl
private theorem join {ι α β:Type} [DecidableEq β] (s :Finset ι)
   (Ax :ι→Finset α) (t:Finset β) (e :ι→α→β) (f :ι→α→ℤ) (g:β→ℤ)
   (hi : ∀ i j x y,x∈Ax i→y∈Ax j→e i x=e j y →
     (⟨i,x⟩:Σ _:ι,α)=⟨j,y⟩)
   (hm : ∀ i x,x∈Ax i→e i x∈t)
   (hf : ∀ i x,x∈Ax i→f i x≤g (e i x)) (hg : ∀ b,0≤g b) :
   (∑ i∈s,∑ x∈Ax i,f i x) ≤ ∑ b∈t,g b:= by
 rw [sum_sigma']
 let loc: (Σ _:ι,α)→β:= fun x=>e x.1 x.2
 apply sum_le_sum_of_injOn (g:=g) loc
 · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
   exact hi i j x y (mem_sigma.mp hx).2 (mem_sigma.mp hy).2 h
 · intro b hb
   obtain ⟨⟨i,x⟩,hx,rfl⟩:=mem_image.mp hb
   exact hm i x (mem_sigma.mp hx).2
 · rintro ⟨i,x⟩ hx
   exact hf i x (mem_sigma.mp hx).2
 · intro b _ _
   exact hg b
private theorem embed_bounds (i:Fin 7) (x :Cell) (hx :x∈aU i) :
  (embed i x).1<6252∧(embed i x).2<6559-(embed i x).1 := by
 simp only [embed,blockOf]
 obtain ⟨hq₁,hq₂,ho₁,ho₂,_,_⟩:=DN i x hx
 constructor <;> omega
private theorem region_le_of_bounds (Q U:ℕ)
    (hm : ∀ i x,x∈aU i→(embed i x).1<Q∧(embed i x).2<U-(embed i x).1) :
    (∑ i:Fin 7,∑ x∈aU i,cy i x) ≤
        (↑(∑ q∈range Q,∑ u∈range (U-q),m5 q u (pick q u)) :ℤ) := by
  let t:Finset Block :=(range Q).sigma (fun q=>range (U-q))
  have hmem (i) (x) (hx :x∈aU i) :embed i x∈t:= by
    simpa only [t,mem_sigma,mem_range] using hm i x hx
  have hb:=join (ι:=Fin 7) (α:=Cell) (β:=Block)
    univ aU t embed cy value embed_inj hmem score_le
    (fun _=>Int.natCast_nonneg _)
  simpa only [t,sum_sigma,value,Nat.cast_sum] using hb
theorem region_le :
    (∑ i:Fin 7,∑ x∈aU i,cy i x) ≤
        (↑(∑ q∈range 6252,∑ u∈range (6559-q),m5 q u (pick q u)) :ℤ) :=
  region_le_of_bounds 6252 6559 embed_bounds
end qxVnKgd
end
section
set_option autoImplicit true
namespace qxVnKgd
open Finset P5_8_2
def c1 :Prop :=0xe8816aca9c ≤ ∑ x∈aU 0,cy 0 x
def c2 :Prop :=0x11eecc1e06 ≤ ∑ x∈aU 1,cy 1 x
def c3:Prop :=0x147a546f66d ≤ ∑ x∈aU 3,cy 3 x
def c4 :Prop :=0x532827c33 ≤ ∑ x∈aU 4,cy 4 x
def c5:Prop :=0x54dcf32e1 ≤ ∑ x∈aU 5,cy 5 x
theorem of_children (h1 :c1) (h2 :c2) (h3:c3) (h4 :c4) (h5:c5) :P5_8_2.c4 := by
 refine ⟨pick,?_⟩
 have h:=region_le
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
 change (∑ x∈aU 0,cy 0 x)+((∑ x∈aU 1,cy 1 x) +
   ((∑ x∈aU 2,cy 2 x)+((∑ x∈aU 3,cy 3 x) +
     ((∑ x∈aU 4,cy 4 x)+((∑ x∈aU 5,cy 5 x) + ∑ x∈aU 6,cy 6 x)))))≤_ at h
 rw [total_left,total_both] at h
 simp only [c1,c2,c3,c4,c5] at h1 h2 h3 h4 h5
 exact Int.ofNat_le.mp (show (0x47a97605ca1 :ℤ)≤_ by omega)
end qxVnKgd
end

end ZMerged_DdZW31ykd

section ZMerged_DdZZ4xzRc
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
open _root_ renaming Algebra.algebraMap→c9,CommRing→nI,DecompositionMonoid→ ox,Fin.sum_univ_two→ oK,Finset.filter_subset→pz,Finset.prod_dvd_prod_of_subset→ oY,Function.Injective→n5,Ideal.mem_span_singleton→pU,Ideal.span→ ov,IsDomain→ oj,IsRelPrime→lJ,Module.Finite→ oy,Module.Flat→nX,Multiset.toFinset_prod_dvd_prod→pG,MvPolynomial→lI,MvPolynomial.map→ oz,MvPolynomial.optionEquivRight→p5,Nat.mul_le_mul_left→ oZ,P5_8.Equation→aU,PolynomialDifferential.jetDegree→cy,PolynomialDifferential.jetTotalDegree→mD,PolynomialDifferential.separant→lz,ReedSolomon.HiddenDerivative.SourceColumn.interpolant→lV,StrongNormalizationMonoid→pL,Submodule→ oq,UniqueFactorizationMonoid→pQ,UniqueFactorizationMonoid.strongNormalizationMonoid→pC,apQ.initial→ oD,ringChar→nq
section
set_option autoImplicit true
namespace qyOiD7d
open i4 (K p)

open P5_8_3 (mem_nativeBand)
open PolynomialDifferential MvPolynomial
private theorem separant_not_dvd {F:aU} {i:Fin 3}
  (hF:F≠0) (hi:0<cy F i) (hc:cy F i< nq K) :
  ¬ F∣lz F i:= by
 have hn:=separant_ne_zero F i
  (jetDegreeCastsNeZero_of_ringChar (Or.inr hc) _ hi le_rfl)
 have hd:=jetDegree_separant_le_sub_one F i
 rintro ⟨S,he⟩
 have hS:S≠0:= fun h=>hn (by rw [he,h,mul_zero])
 unfold cy at hd hi
 rw [he,degreeOf_mul_eq hF hS] at hd
 omega
private theorem cNr (i:Fin 3) {F:aU} (hF:Prime F)
    (hsep : ¬ F∣lz F i) (a :ℕ) (ha :a< nq K)
    {S:aU} (hS : ¬ F∣S) :
    ¬ F∣jetDerivative (F^a*S) i a := by
  induction a generalizing S with
  | zero=>simpa only [pow_zero,one_mul,jetDerivative_zero] using hS
  | succ a ih =>
    let V:=((a+1 :ℕ) :aU)*(lz F i*S)+F*lz S i
    have hstep:lz (F^(a+1)*S) i=F^a*V:= by
      rw [lz ,pderiv_mul,pderiv_pow,Nat.add_sub_cancel,pow_succ F a]
      dsimp only [V,lz]
      ring
    have hu:IsUnit ((a+1 :ℕ) :aU) := by
      rw [← map_natCast (C:K →+* aU)]
      exact (isUnit_iff_ne_zero.mpr
        (natCast_ne_zero_of_ringChar_eq_zero_or_lt (Or.inr ha) (Nat.succ_pos _) le_rfl)).map C
    have hV : ¬ F∣V:= by
      intro hd
      have h:=(dvd_add_left (dvd_mul_right F (lz S i))).mp hd
      exact (hF.dvd_or_dvd (hu.dvd_mul_left.mp h)).elim hsep hS
    rw [jetDerivative_eq_iterate,Function.iterate_succ_apply]
    change ¬ F∣jetDerivative (lz (F^(a+1)*S) i) i a
    rw [hstep]
    exact ih (Nat.lt_of_succ_lt ha) hV
private theorem exact_power {F R:aU} {l:ℕ}
   (h : ¬ F^l∣R) : ∃ a<l,F^a∣R ∧ ¬ F^(a+1)∣R:= by
 induction l with
 | zero=>exact (h (by rw [pow_zero]; exact one_dvd _)).elim
 | succ a ih =>
   by_cases hd:F^a∣R
   · exact ⟨a,Nat.lt_succ_self a,hd,h⟩
   · obtain ⟨b,hb,hdiv,hnext⟩:=ih hd
     exact ⟨b,hb.trans (Nat.lt_succ_self a),hdiv,hnext⟩
theorem proof :P5_8_3.c3:= by
 intro F R l hF hpos hsmall hband hderiv
 obtain ⟨i,hi⟩ : ∃ i:Fin 3,0<cy F i:= by
  by_contra! hn
  have hw:=jetTotalDegree_le_mul F hn
  simp only [Nat.mul_zero] at hw
  exact (Nat.not_lt_of_ge hw) hpos
 have hchar :nq K=p:=ringChar.eq K p
 have hf :cy F i< nq K:= by
  rw [hchar]
  exact (jetDegree_le_total F i).trans_lt (hsmall.trans_lt (by decide))
 have hr :cy R i< nq K:= by
  rw [hchar]
  exact (jetDegree_le_total R i).trans_lt ((mem_nativeBand.mp hband).1.trans_lt (by decide))
 by_contra hnot
 obtain ⟨a,hal,⟨S,hRS⟩,hnext⟩:=exact_power hnot
 have hR:R≠0:= by
  rintro rfl
  exact hnot (dvd_zero _)
 have hS:S≠0:= fun h=>hR (by rw [hRS,h,mul_zero])
 have hquot : ¬ F∣S:= by
  rintro ⟨U,rfl⟩
  exact hnext ⟨U,hRS.trans (by rw [pow_succ F a,mul_assoc])⟩
 have hdeg:cy R i=a*cy F i+jetDegree S i:= by
  rw [hRS]
  simp only [cy ,degreeOf_mul_eq (pow_ne_zero _ hF.ne_zero) hS,
    degreeOf_pow_eq _ _ _ hF.ne_zero]
 have ha :a≤ cy R i:= by
  rw [hdeg]
  calc
    a=a*1 :=(Nat.mul_one a).symm
    _≤a*cy F i:=oZ a hi
    _≤_:=Nat.le_add_right _ _
 exact cNr i hF.prime (separant_not_dvd hF.ne_zero hi hf)
  a (ha.trans_lt hr) hquot (hRS ▸ hderiv i a hal)
end qyOiD7d
end
section
set_option autoImplicit true
namespace qVHZuid
noncomputable section
open i4 P5_8 PolynomialDifferential UniqueFactorizationMonoid
open scoped BigOperators
local instance :pL Equation :=
 pC
private def cVd:aU →+* BL 2 :=
 (oz apQ.RG).comp
   (p5 K (Fin 3)).toAlgHom.toRingHom
private theorem initialHom_apply (F:aU) :cVd F=oD F :=
 (apQ.b6h F).symm
private theorem initial_unit {F:aU} (hn:F≠0) (hd:mD F=0) :
  IsUnit (cVd F) := by
 rw [initialHom_apply]
 have hdeg: (oD F).totalDegree=0 :=
  (congrArg Jn.B (P5_8_3.initial_caps F)).trans hd
 have he :=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
 have hc: (oD F).coeff 0≠0:= by
  intro hz
  exact apQ.b6j hn (by rw [he,hz,map_zero])
 rw [he]
 exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
theorem proof :P5_8_3.c4 := by
  classical
  intro Q P hQ _
  obtain ⟨L,R,D,hrel,hL,hR⟩:=exists_reduced_factors Q hQ P
  have hDQ:D ∣Q:=⟨L,hL.symm⟩
  have hDP:D ∣P:=⟨R,hR.symm⟩
  have hD:=ne_zero_of_dvd_ne_zero hQ hDQ
  let fs :=normalizedFactors D
  let js :=fs.toFinset.filter (fun F=>0< mD F)
  let G:Equation := ∏ F∈js,F
  have hmem {F:aU} (hf :F∈js) :F∈normalizedFactors D :=
    Multiset.mem_toFinset.mp (Finset.mem_filter.mp hf).1
  have hprod:Associated fs.prod D:=prod_normalizedFactors hD
  have hG:G∣D :=
    (oY js fs.toFinset id (pz _ _)).trans
      ((pG fs).trans hprod.dvd)
  refine ⟨⟨G,D,L,R,hG,hL.symm,hR.symm,hrel,?_,?_⟩⟩
  · refine ⟨fs.card,?_⟩
    rw [← initialHom_apply,← initialHom_apply]
    refine (map_dvd cVd hprod.symm.dvd).trans ?_
    rw [map_multiset_prod]
    have hf (F:aU) (hm:F∈fs) :cVd F∣cVd G:= by
      by_cases hj:0< mD F
      · exact map_dvd cVd (Finset.dvd_prod_of_mem id
          (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm,hj⟩:F∈js))
      · exact (initial_unit (ne_zero_of_mem_normalizedFactors hm) (Nat.eq_zero_of_not_pos hj)).dvd
    simpa only [Multiset.map_const',Multiset.prod_replicate] using
      (Multiset.prod_dvd_prod_of_dvd cVd (fun _=>cVd G) hf)
  · intro T l hall
    unfold G
    rw [← Finset.prod_pow]
    have hirr (F:aU) (hf :F∈js) :Irreducible F :=
      irreducible_of_normalized_factor F (hmem hf)
    apply Finset.prod_dvd_of_isRelPrime
    · intro F hf E he hne
      exact ((hirr F hf).isRelPrime_iff_not_dvd.mpr
        (fun hd=>hne (normalizedFactors_eq_of_dvd D F (hmem hf) E (hmem he) hd))).pow
    · intro F hf
      have hd:=dvd_of_mem_normalizedFactors (hmem hf)
      exact hall F (hirr F hf) (hd.trans hDQ) (hd.trans hDP) (Finset.mem_filter.mp hf).2
end
end qVHZuid
end
section
set_option autoImplicit true
namespace q0KdFsb
noncomputable section
open i4 apQ MvPolynomial RingTheory.Sequence
open scoped Pointwise Polynomial
private theorem regular_pair_iff {R:Type*} [nI R] [oj R]
   [ox R] {a b:R} (ha :a≠0) :
   IsWeaklyRegular R [a,b]↔lJ a b:= by
 rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff]
 have hreg:IsSMulRegular R a := fun _ _ h=>mul_left_cancel₀ ha h
 rw [and_iff_right hreg]
 have hI:a•(⊤ : oq R R)=(ov {a} : Ideal R) := by
   rw [← Submodule.ideal_span_singleton_smul]
   exact Ideal.mul_top (ov ({a} : Set R))
 unfold QuotSMulTop
 rw [hI,isSMulRegular_iff_right_eq_zero_of_smul]
 let q:=Ideal.Quotient.mk (ov {a})
 change (∀ x,b•x=0→x=0)↔lJ a b
 have hq (x :R) :q x=0↔a∣x := by
   rw [Ideal.Quotient.eq_zero_iff_mem,pU]
 constructor
 · intro h d hdA hdB
   obtain ⟨u,hu⟩:=hdA
   obtain ⟨v,hv⟩:=hdB
   have hm:a∣b*u:=⟨v,by rw [hv,hu]; ac_rfl⟩
   have hz :b•q u=0:=(hq _).mpr hm
   obtain ⟨w,hw⟩:=(hq _).mp (h _ hz)
   exact isUnit_iff_dvd_one.mpr ⟨w,mul_left_cancel₀ ha (calc
     a*1=d*u:= by rw [mul_one,hu]
     _=a*(d*w) := by rw [hw]; ac_rfl)⟩
 · intro h x hx
   obtain ⟨u,rfl⟩:=Ideal.Quotient.mk_surjective x
   exact (hq _).mpr (h.dvd_of_dvd_mul_left ((hq _).mp hx))
private theorem flat_relPrime {R S:Type*} [nI R] [nI S] [oj R]
   [oj S] [ox R] [ox S] [Algebra R S]
   [nX R S] (hinj:n5 (c9 R S))
   {a b:R} (h:lJ a b) :lJ (c9 R S a) (c9 R S b) := by
 by_cases ha :a=0
 · subst a
   rw [map_zero,isRelPrime_zero_left]
   exact (isRelPrime_zero_left.mp h).map (c9 R S)
 have ha' : c9 R S a≠0:= fun h0=>ha (hinj (h0.trans (map_zero _).symm))
 exact (regular_pair_iff ha').mp
   ((regular_pair_iff ha).mpr h |>.of_flat)
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem map_relPrime {R S σ:Type*} [nI R] [nI S] [oj R]
    [oj S] [pQ R] [pQ S] [Algebra R S]
    [nX R S] (hinj:n5 (c9 R S))
    {a b:lI σ R} (h:lJ a b) :
    lJ (oz (c9 R S) a) (oz (c9 R S) b) := by
  have :nX (lI σ R) (lI σ S) :=
    Module.Flat.isBaseChange R (lI σ R) S (lI σ S)
      (Algebra.IsPushout.out (R:=R) (S:=lI σ R) (R' := S)
        (S' := lI σ S))
  exact flat_relPrime (MvPolynomial.map_injective _ hinj) h
theorem proof :P5_8_3.c5:= by
 intro L R h
 let e :=p5 K (Fin 3)
 have he :lJ (e L) (e R) :=
  IsRelPrime.of_map e.symm (by simpa only [AlgEquiv.symm_apply_apply] using h)
 have :nX (Polynomial K) FX:=IsLocalization.flat _ (nonZeroDivisors (Polynomial K))
 have :nX (Polynomial K) nU:=Module.Flat.trans (Polynomial K) FX nU
 have hcenter :c9 (Polynomial K) nU=RG:=IsScalarTower.algebraMap_eq (Polynomial K) FX nU
 have hi:n5 (c9 (Polynomial K) nU) :=hcenter.symm ▸ bch
 rw [b6h,b6h,← hcenter]
 exact map_relPrime hi he
end
end q0KdFsb
end
section
set_option autoImplicit true
namespace qmRQvQa
noncomputable section
open i4 P5_8 P5_8_3 PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial
open i4 (bYf)

set_option backward.isDefEq.respectTransparency false
theorem finiteWeighted {d:ℕ} (v :JetVariable d→ℕ) (hv : ∀ i,v i≠0) (T:ℕ) :
  oy K (restrictWeightedDegree v T:oq K (DifferentialPolynomial K d)) :=
 Module.Finite.iff_fg.mpr (restrictWeightedDegree_fg v hv T)
instance finiteRows (w:Node→K) (T:ℕ) :oy K (rows w T) := by
 let:=finiteWeighted (differentialWeight (d:=2) N) (by
   intro i
   cases i with
   | none=>decide
   | some j=>exact (differentialWeight_some_pos_of_order_lt_degree (by decide :2<N) j).ne') T
 exact Submodule.finiteDimensional_of_le
   (show rows w T≤ restrictWeightedDegree (differentialWeight N) T from
     fun _ h=>h.1.2)
theorem matrix_dimension (a :ℕ) (s :Source) (hshape :Rz s)
    (hb:N*s.B≤ s.m*a) (hp:0<s.m*a) (w:Node→K)
    (V:oq K aU) [oy K V]
    (hV : ∀ R:aU,R∈nativeBand ⟨s.B,s.J,s.C⟩ →
      differentialWeightedDegree N R<s.m*a →
      (∀ i,SatisfiesLocalConstraints s.m (node i) (w i) R)→R∈V) :
    Fintype.card (apU a s)≤Vv a s w+Module.finrank K V:= by
  classical
  let cols :=column a s
  let M:=localConstraintMatrix s.m (fun i=>node i) w cols
  let f : (apU a s→K) →ₗ[K] Equation := {
    toFun:=lV cols
    map_add' v z := by
      simp only [lV,Pi.add_apply,map_add,Finset.sum_add_distrib]
    map_smul' c v := by
      simp only [lV,Pi.smul_apply,map_smul,
        Finset.smul_sum,RingHom.id_apply] }
  have hf (v :M.mulVecLin.ker) :f v.val∈V:= by
    have hsupp (u) (hu:u∈(f v.val).support) : ∃ i,u=(cols i).exponent:= by
      apply amZ.ef8 (RingHom.id K) cols v.val u
      change u∈(lV cols v.val).support at hu
      simpa only [MvPolynomial.map_id] using hu
    refine hV _ ?_ ?_ ?_
    · refine mem_nativeBand.mpr ⟨?_,?_,?_⟩
      · apply Finset.sup_le
        intro u hu
        obtain ⟨i,rfl⟩:=hsupp u hu
        change totalJetDegree (cols i).exponent≤ s.B
        simpa [cols,column,Jet.q,oK,Nat.add_assoc] using
          (hshape.support _ i.1.property).1
      · apply Finset.sup_le
        intro u hu
        obtain ⟨i,rfl⟩:=hsupp u hu
        change (cols i).exponent.weight i4.indexWeight≤ s.J
        simpa [cols,column,i4.indexWeight,SourceColumn.weight_exponent,oK,
          Jet.v,Nat.mul_comm] using (hshape.support _ i.1.property).2.1
      · apply MvPolynomial.degreeOf_le_iff.mpr
        intro u hu
        obtain ⟨i,rfl⟩:=hsupp u hu
        change (cols i).exponent (some (1 :Fin 2).succ)≤ s.C
        rw [SourceColumn.exponent_succ]
        exact (hshape.support _ i.1.property).2.2
    · apply (Finset.sup_lt_iff hp).mpr
      intro u hu
      obtain ⟨i,rfl⟩:=hsupp u hu
      have hx :=i.2.isLt
      have hq:=(oZ N (hshape.support _ i.1.property).1).trans hb
      simp only [width,Jet.q,Jet.v,N] at hx hq
      rw [SourceColumn.weight_exponent]
      simp [cols,column,differentialWeight,oK,N]
      omega
    · exact (localConstraintMatrix_mulVec_eq_zero_iff s.m node w cols v.val).mp v.property
  let g:M.mulVecLin.ker →ₗ[K] V :=
    (f.comp M.mulVecLin.ker.subtype).codRestrict V hf
  have hg:n5 g:= by
    intro v z h
    have he :f v.val=f z.val :=congrArg Subtype.val h
    apply Subtype.ext
    funext i
    have hc:=congrArg (fun Q:aU=>Q.coeff (cols i).exponent) he
    change (lV cols v.val).coeff (cols i).exponent =
      (lV cols z.val).coeff (cols i).exponent at hc
    have ci:n5 cols :=bYf a s
    simpa only [SourceColumn.coeff_interpolant ci] using hc
  have hdim:=LinearMap.finrank_le_finrank_of_injective hg
  have hrank :=M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrank
  change Vv a s w+Module.finrank K M.mulVecLin.ker =
    Fintype.card (apU a s) at hrank
  exact hrank.ge.trans (Nat.add_le_add_left hdim _)
end
end qmRQvQa
end

end ZMerged_DdZZ4xzRc

section ZMerged_DdZvOdgMc
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Finsupp.optionElim_some → zX5, Finsupp.some_optionElim → zpo, Finsupp.weight_optionElim → zVB, Function.Injective → zq4, LinearMap.finrank_le_finrank_of_injective → zdv, Module.Finite → zAa, Module.finrank → zsE, MvPolynomial → z3y, Submodule.mem_bot → zLn
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
section
set_option autoImplicit true
namespace qyV6B3d
set_option quotPrecheck false in
local notation "kU" => receipt 2542 rfl (by decide +kernel) (by decide +kernel)
end qyV6B3d
end
section
set_option autoImplicit true
namespace qmRQvQa
noncomputable section
open i4 P5_8 P5_8_3 PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial Finset
open P5_8_3 (mem_rows)
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
private abbrev weight:=differentialWeight (d:=2) N
private abbrev Exponent:=Fin 3 →₀ ℕ
private def boundaryExponent (T:ℕ) (u:Exponent) :JetVariable 2 →₀ ℕ :=
 u.optionElim (T - u.weight (fun j=>N - j.val))
private theorem boundary_inj (T:ℕ) :zq4 (boundaryExponent T) :=
 fun _ _ h=> by
  simpa only [boundaryExponent,zpo] using congrArg Finsupp.some h
private def pullback {F α β:Type} [Semiring F] {f :α→β} (hf :zq4 f) :
   AddMonoidAlgebra F β →ₗ[F] AddMonoidAlgebra F α :=
 (AddMonoidAlgebra.coeffLinearEquiv F (S:=F) (M:= α)).symm.toLinearMap ∘ₗ
   Finsupp.lcomapDomain (R:=F) (M:=F) f hf ∘ₗ
   (AddMonoidAlgebra.coeffLinearEquiv F (S:=F) (M:=β)).toLinearMap
private def boundary (T:ℕ) :Equation →ₗ[K] z3y (Fin 3) K :=
 pullback (boundary_inj T)
private theorem boundary_coeff (T:ℕ) (R:Equation) (u:Exponent) :
  (boundary T R).coeff u=R.coeff (boundaryExponent T u) := by
 change (Finsupp.comapDomain (boundaryExponent T) (AddMonoidAlgebra.coeff R) (boundary_inj T).injOn) u= _
 exact Finsupp.comapDomain_apply _ _ _ _
private theorem bVx {T:ℕ} {R:Equation}
    (hR:R.weightedTotalDegree weight≤T) (hz :boundary T R=0) :
    ∀ u∈R.support,u.weight weight<T:= by
  intro u hu
  apply lt_of_le_of_ne ((le_weightedTotalDegree weight hu).trans hR)
  intro he
  have hw:u.weight weight=u none+u.some.weight (fun j=>N - j.val) := by
    calc
      _=(u.some.optionElim (u none)).weight weight:= by rw [zX5]
      _ = _:= by
        have h:weight=fun j=>j.elim 1 (fun i=>N - i.val) := by
          funext j
          cases j <;> rfl
        rw [h,zVB,one_mul]
  have hx :boundaryExponent T u.some=u:= by
    rw [boundaryExponent,← he,hw,Nat.add_sub_cancel,zX5]
  have hc:=congrArg (fun P:z3y (Fin 3) K=>P.coeff u.some) hz
  rw [boundary_coeff,hx,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hc
  exact (mem_support_iff.mp hu) hc
private theorem boundary_band {s :Jn} {R:Equation} (hR:R∈nativeBand s) (T:ℕ) :
   boundary T R∈symbolBand s := by
 apply (mem_restrictSupport_iff K).mpr
 intro u hu
 have hm:boundaryExponent T u∈R.support :=
   mem_support_iff.mpr (by simpa only [boundary_coeff] using mem_support_iff.mp hu)
 have ⟨hB,hJ,hC⟩:=mem_nativeBand.mp hR
 refine ⟨?_,?_,?_⟩
 · have h:=(le_weightedTotalDegree jetDegreeWeight hm).trans hB
   have hw: (jetDegreeWeight:JetVariable 2→ℕ)=fun j=>j.elim 0 (fun _=>1) := by
    funext j
    cases j <;> rfl
   simpa only [hw,Finsupp.weight_elim_zero_one,boundaryExponent,zpo] using h
 · have h:=(le_weightedTotalDegree i4.indexWeight hm).trans hJ
   change (boundaryExponent T u).weight (fun j=>j.elim 0 Fin.val)≤ s.J at h
   simpa only [boundaryExponent,zVB,zero_mul,zero_add] using h
 · have h:=(monomial_le_degreeOf (some (Fin.last 2)) hm).trans hC
   simpa only [boundaryExponent,Finsupp.optionElim_apply_some] using h
private instance finiteSymbols (s :Jn) :zAa K (symbolBand s) := by
 let v := fun _:Fin 3=>(1 :ℕ)
 let W:Submodule K (z3y (Fin 3) K) :=restrictWeightedDegree v s.B
 let:zAa K W :=
  Module.Finite.iff_fg.mpr (restrictWeightedDegree_fg v (fun _=>one_ne_zero) s.B)
 apply Submodule.finiteDimensional_of_le (S₂:=W)
 apply restrictSupport_mono
 intro u hu
 change u.weight (fun _=>1)≤ s.B
 rw [← Finsupp.degree_eq_weight_one]
 exact hu.1
private def previous (w:Node→K) (T:ℕ) :Submodule K Equation :=
 if T=0 then ⊥ else rows w (T - 1)
private instance finitePrevious (w:Node→K) (T:ℕ) :
   zAa K (previous w T) := by
 by_cases h:T=0
 · rw [previous,ite_eq_left h]
   infer_instance
 · rw [previous,ite_eq_right h]
   infer_instance
theorem caps_pow (G:Equation) (hG:G≠0) (l:ℕ) :
    caps (G^l)=powerCaps (caps G) l:= by
  have hw (v :JetVariable 2→ℕ) (r :ℕ) :
      (G^r).weightedTotalDegree v=r*G.weightedTotalDegree v := by
    induction r with
    | zero=>rw [pow_zero,← C_1,weightedTotalDegree_C,Nat.zero_mul]
    | succ r ih =>
      calc
        _=(G^r*G).weightedTotalDegree v :=congrArg (weightedTotalDegree v) (pow_succ G r)
        _ = _:=(weightedTotalDegree_mul v (G^r) G (pow_ne_zero _ hG) hG).trans
          ((congrArg (· + G.weightedTotalDegree v) ih).trans (Nat.succ_mul ..).symm)
  unfold caps powerCaps jetTotalDegree jetDegree
  rw [hw,hw,← weightedTotalDegree_piSingle,← weightedTotalDegree_piSingle,hw]
theorem S6 (w:Node→K) (T:ℕ) (H :Equation) (hH :H≠0)
    (hd : ∀ R∈rows w T,H∣R) :
    zsE K (rows w T)≤zsE K (previous w T) +
      if dM (caps H) donorCaps then
        zsE K (symbolBand (donorCaps.wD (caps H))) else 0:= by
  classical
  by_cases hs :dM (caps H) donorCaps∧H.weightedTotalDegree weight≤T
  swap
  · have he :rows w T = ⊥ := by
      apply bot_unique
      intro R hR
      rw [zLn]
      by_contra hn
      obtain ⟨hc,hw,_⟩:=mem_rows.mp hR
      have ⟨hb,hj,ht⟩:=caps_dvd (hd R hR) hn
      have ⟨cb,cj,ct⟩:=mem_nativeBand.mp hc
      exact hs ⟨⟨hb.trans cb,hj.trans cj,ht.trans ct⟩,
        (weightedTotalDegree_le_of_dvd weight (hd R hR) hn).trans hw⟩
    rw [he,finrank_bot]
    exact Nat.zero_le _
  rw [ite_eq_left hs.1]
  let mulH :=LinearMap.mulLeft K H
  let Q:=(rows w T).comap mulH
  let m:Q →ₗ[K] rows w T :=
    (mulH.comp Q.subtype).codRestrict _ (fun L=>L.property)
  have hm:zq4 m:= by
    intro L R he
    exact Subtype.ext (mul_left_cancel₀ hH (congrArg Subtype.val he))
  have hsurj:Function.Surjective m:= by
    intro R
    obtain ⟨L,hL⟩:=hd R.val R.property
    refine ⟨⟨L,?_⟩,Subtype.ext hL.symm⟩
    change H*L∈rows w T
    rw [← hL]
    exact R.property
  let e :=LinearEquiv.ofBijective m ⟨hm,hsurj⟩
  let:zAa K Q:=Module.Finite.of_injective m hm
  let s :=donorCaps.wD (caps H)
  let U:=T - H.weightedTotalDegree weight
  have hcap (L:Q) :L.val∈nativeBand s := by
    by_cases hz :L.val=0
    · rw [hz]
      exact Submodule.zero_mem _
    · have hn: (m L).val≠0:=mul_ne_zero hH hz
      exact mem_nativeBand.mpr
        (c54 hn dvd_rfl rfl (mem_nativeBand.mp (mem_rows.mp (m L).property).1))
  let b:Q →ₗ[K] symbolBand s :=
    ((boundary U).comp Q.subtype).codRestrict _ (fun L=>boundary_band (hcap L) U)
  have hb:zsE K b.range≤zsE K (symbolBand s) :=
    zdv b.range.subtype_injective
  have hk (L:b.ker) :H*L.val.val∈previous w T:= by
    obtain ⟨hc,hw,hl⟩:=mem_rows.mp (m L.val).property
    change (H*L.val.val).weightedTotalDegree weight≤T at hw
    have hstrict (hn:L.val.val≠0) : (H*L.val.val).weightedTotalDegree weight<T:= by
      have hz :boundary U L.val.val=0:=congrArg Subtype.val (LinearMap.mem_ker.mp L.property)
      rw [weightedTotalDegree_mul _ _ _ hH hn] at hw ⊢
      have hle :L.val.val.weightedTotalDegree weight≤U:=Nat.le_sub_of_add_le (by omega)
      obtain ⟨u,hu⟩:=support_nonempty.mpr hn
      have hu' := bVx hle hz u hu
      have hlt:L.val.val.weightedTotalDegree weight<U :=
        (Finset.sup_lt_iff (by omega :0<U)).mpr (bVx hle hz)
      exact (Nat.add_lt_add_left hlt _).trans_le (Nat.add_sub_of_le hs.2).le
    unfold previous
    split
    · rename_i hT
      rw [zLn]
      by_contra hn
      have :=hstrict (right_ne_zero_of_mul hn)
      omega
    · rename_i hT
      refine mem_rows.mpr ⟨hc,?_,hl⟩
      by_cases hn:L.val.val=0
      · rw [hn,mul_zero]
        exact Nat.zero_le _
      · exact Nat.le_sub_one_of_lt (hstrict hn)
  let g:b.ker →ₗ[K] previous w T :=
    ((mulH.comp Q.subtype).comp b.ker.subtype).codRestrict _ hk
  have hker :zsE K b.ker≤zsE K (previous w T) := by
    apply zdv (f :=g)
    intro L R he
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hH (congrArg Subtype.val he)))
  rw [← e.finrank_eq,← b.finrank_range_add_finrank_ker,Nat.add_comm]
  exact Nat.add_le_add hker hb
theorem telescope (w:Node→K) (W:ℕ) (c:ℕ→ℕ)
   (h : ∀ T≤W,zsE K (rows w T)≤zsE K (previous w T)+c T) :
   zsE K (rows w W) ≤ ∑ T∈range (W+1),c T:= by
 induction W with
 | zero =>
   have h0:previous w 0 = ⊥ := by simp [previous]
   have hh:=h 0 le_rfl
   rw [h0,finrank_bot,zero_add] at hh
   simpa only [Nat.zero_add,sum_range_one] using hh
 | succ W ih =>
   have hW:=h (W+1) le_rfl
   have hprev :previous w (W+1)=rows w W:= by simp [previous]
   rw [hprev] at hW
   rw [sum_range_succ]
   exact hW.trans (Nat.add_le_add_right (ih (fun T hT=>h T (hT.trans (Nat.le_succ W)))) _)
end
end qmRQvQa
end

end ZMerged_DdZvOdgMc

section ZMerged_DdZdwiBha
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Fin.last → zym, Finset → zJe, Finset.sum_add_distrib → zfW, Finset.sum_mul → zkq, Fintype.card → zhP, Fintype.equivFinOfCardEq → zFl, MvPolynomial.eval → zY9, Nat.add_le_add → z9f, Nat.add_le_add_left → z3b, Nat.cast_nonneg → zqJ, Nat.le_add_right → z8K, Nat.mul_add → zws, Nat.mul_le_mul_left → zBI
section
set_option autoImplicit true
set_option maxRecDepth 100000
namespace P6_8
open i4 Finset
open P5_8 (Jn Gq small smallCaps donorCaps chartCaps tariffShape tW properDegree componentCap)
open scoped BigOperators
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
local notation:65 s:65 " +[" len "," val "]" => extendSum (n:=len) (y :=val) s rfl






















































































































































































































































end P6_8
end
section
set_option autoImplicit true
namespace P6_8
noncomputable section
open i4 MvPolynomial Finset Filter
open P5_8 (Jn Equation ProperCharts caps smallCaps donorCaps chartCaps properDegree componentCap)
open P5_8_5
open scoped BigOperators Polynomial
open P5_8_5 (cp0)
open P5_8_5 (within mix_mono mix_symm jetCaps_ok repair_ok bct floor_mix)
open qTS2oyd (addCaps jetCaps_mul)
open i4 (aTZ)


































































































































end
end P6_8
end
section
set_option autoImplicit true
set_option maxRecDepth 4000
namespace P6_8
noncomputable section
open i4 apQ MvPolynomial PolynomialDifferential UniqueFactorizationMonoid
open P5_8 (small small_shape ProperCharts chartOpen ke)
open scoped Polynomial BigOperators
open cxa (cVd cfE)





























































































end
end P6_8
end
section
set_option autoImplicit true
namespace P6_8
noncomputable section
open i4 Finset PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps tariffShape)
open scoped Polynomial BigOperators







































































































end
end P6_8
end
section
set_option autoImplicit true
namespace P6_8
noncomputable section
open i4 PolynomialDifferential Finset
open P5_8 (Equation small small_shape)
open scoped Polynomial
def c1 :Prop :=P5_8_2.c4



































end
end P6_8
end

end ZMerged_DdZdwiBha

section ZMerged_DdZZ6ou4c
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Fin.sum_univ_succ → zCS, Int.reduceAdd → z10, Int.reduceDiv → zS8, Int.reduceMod → z6y, Int.reduceSub → zci, MvPolynomial.eval → zY9, Nat.add_le_add_left → z3b, Nat.sub_le_sub_right → zIu, Polynomial → zM1, Polynomial.C → z1z, Polynomial.coeff_C → zFI, RingHom.injective → zyB, Submodule.subset_span → zBO
section
set_option autoImplicit true
namespace P6_8_2
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative gR
open aR (ao embed extend af jet Z8 wU)
open i4 (K Node node N gap close)
open P5_8 (bo8 Equation)
open P5_8_3 (rows)

open anj (line bdm bfX)
open bzr (cX8)
open qC8CERb (coeffForm specialize Yw shift_jetDerivative coeff_iterate_zero atJet_eq_const)

























































































































end
end P6_8_2
end
section
set_option autoImplicit true
namespace P6_8_2
noncomputable section
open i4 PolynomialDifferential MvPolynomial Finset ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark UniqueFactorizationMonoid
open P5_8 (Equation small smallCaps bo8 donorCaps donor_shape Jn caps Gq)
open P5_8_3 (rows nativeBand dM powerCaps layerBound layerCost mem_nativeBand actual_caps initial_caps repair_band c54)

open scoped Polynomial BigOperators
open P5_8_3 (mem_rows derivative_band initial_mul)
open P5_8_3 (cofactor_eq group_cutoffs)
open qmRQvQa (matrix_dimension)
open qmRQvQa (S6 telescope caps_pow)
set_option maxHeartbeats 500000
set_option maxRecDepth 1800




















































































































































end
end P6_8_2
end
section
set_option autoImplicit true
namespace P6_8_1
open Finset P5_8_2 qxVnKgd
def aoV (a b c d y :ℤ) :ℤ:=a+b*y+c*y^2+d*(y%2)
def prim (a b c d y :ℤ) :ℤ :=
  6*a*y+3*b*y*(y-1)+c*y*(y-1)*(2*y-1)+6*d*(y/2)
def delta (a b c d l u:ℤ) :ℤ:=prim a b c d u - prim a b c d l
private theorem prim_step (a b c d y :ℤ) :
    prim a b c d (y+1)=prim a b c d y+6*aoV a b c d y := by
  unfold prim aoV
  rw [show (y+1)/2=y/2+y%2 by omega]
  ring
private theorem prim_sum (a b c d l:ℤ) (n:ℕ) :
    6*(∑ i∈range n,aoV a b c d (l+i))=delta a b c d l (l+n) := by
  induction n with
  | zero=>simp [delta]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ,← add_assoc]
    simp only [delta,prim_step]
    ring
theorem inner (f :ℤ→ℤ) {l u:ℤ} (a b c d:ℤ) (hlu:l≤u+1)
    (hf : ∀ y∈Icc l u,4*f y=aoV a b c d y) :
    24*(∑ y∈Icc l u,f y)=delta a b c d l (u+1) := by
  have h:=prim_sum a b c d l (u+1-l).toNat
  rw [← sum_Icc_shift,← sum_congr rfl hf,← mul_sum,
    Int.toNat_of_nonneg (show 0≤u+1-l by omega),
    show l+(u+1-l)=u+1 by ring] at h
  linear_combination h
theorem four_H {x :ℤ} (hx :0≤x) :4*H x=x*(x+2)+x%2 := by
  generalize hq:x/2=q
  have hq' : 0≤q:= by omega
  rcases (show x=2*q∨x=2*q+1 by omega) with rfl | rfl
  · rw [H_even hq',show (2*q)%2=0 by omega]
    ring
  · rw [H_odd hq',show (2*q+1)%2=1 by omega]
    ring
def kA (f :ℤ→ℤ) (l:ℤ) (n:ℕ) :ℤ := ∑ i∈range n,f (l+i)
theorem band_split (f :ℤ→ℤ) (l:ℤ) (m n:ℕ) :
    kA f l (m+n)=kA f l m+kA f (l+m) n:= by
  unfold kA
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_add,← add_assoc]
private theorem gvP (f :ℕ→ℤ) (n:ℕ) :
    (∑ i∈range n,f i) =
      (∑ i∈range ((n+3)/4),f (4*i))+(∑ i∈range ((n+2)/4),f (4*i+1)) +
      (∑ i∈range ((n+1)/4),f (4*i+2))+(∑ i∈range (n/4),f (4*i+3)) := by
  have h :
      (∑ x∈(univ :Finset (Fin 4)).sigma (fun r=>range ((n+3-r.val)/4)),
        f (4*x.2+x.1.val)) = ∑ i∈range n,f i:= by
    refine sum_bij (fun x _=>4*x.2+x.1.val) ?_ ?_ ?_ (fun _ _=>rfl)
    · rintro ⟨r,i⟩ hi
      have hr :=r.isLt
      have hi:=mem_range.mp (mem_sigma.mp hi).2
      exact mem_range.mpr (by dsimp at *; omega)
    · rintro ⟨r,i⟩ _ ⟨s,j⟩ _ hij
      have hr :=r.isLt
      have hs :=s.isLt
      change 4*i+r.val = 4*j+s.val at hij
      have hrs :r=s :=Fin.ext (by omega)
      have hij' : i=j:= by omega
      subst s
      subst j
      rfl
    · intro i hi
      have hi:=mem_range.mp hi
      refine ⟨⟨⟨i%4,by omega⟩,i/4⟩,mem_sigma.mpr ⟨mem_univ _,mem_range.mpr ?_⟩,?_⟩
      · dsimp
        omega
      · dsimp
        omega
  rw [sum_sigma,zCS,zCS,zCS,
    zCS,Fin.sum_univ_zero,add_zero] at h
  rw [← h]
  have h0: (n+3-0)/4=(n+3)/4 := by omega
  have h1 : (n+3-1)/4=(n+2)/4 := by omega
  have h2 : (n+3-2)/4=(n+1)/4 := by omega
  have h3: (n+3-3)/4=n/4 := by omega
  change (∑ i∈range ((n+3-0)/4),f (4*i+0)) +
      ((∑ i∈range ((n+3-1)/4),f (4*i+1)) +
        ((∑ i∈range ((n+3-2)/4),f (4*i+2))+(∑ i∈range ((n+3-3)/4),f (4*i+3))))= _
  rw [h0,h1,h2,h3]
  simp only [add_zero,add_assoc]
theorem quarter (f :ℕ→ℤ) (n:ℕ) (a b c d value :ℤ)
    (hv :sumFormula a b c d n=288*value)
    (hf : ∀ i∈range n,24*f i=poly a b c d i) :
    (∑ i∈range n,f i)=value := by
  have h:=gvl a b c d n
  rw [← sum_congr rfl hf,← mul_sum,hv] at h
  omega
theorem band_value (f :ℤ→ℤ) (l:ℤ) (n:ℕ) {v0 v1 v2 v3 v :ℤ}
    (h0: (∑ i∈range ((n+3)/4),f (l+0+4*(i:ℤ)))=v0)
    (h1 : (∑ i∈range ((n+2)/4),f (l+1+4*(i:ℤ)))=v1)
    (h2 : (∑ i∈range ((n+1)/4),f (l+2+4*(i:ℤ)))=v2)
    (h3: (∑ i∈range (n/4),f (l+3+4*(i:ℤ)))=v3)
    (hv :v0+v1+v2+v3=v) :kA f l n=v := by
  rw [kA,gvP]
  have hs (i r :ℕ) :l+(↑(4*i+r) :ℤ)=l+r+4*(i:ℤ) := by
    push_cast
    ring
  simp only [hs,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_zero] at h0 ⊢
  rw [h0,h1,h2,h3,hv]
end P6_8_1
end
section
set_option autoImplicit true
namespace P6_8_1
open Finset qxVnKgd
def II (x :ℤ) :ℤ := ∑ y∈Icc 1 x,low x x y
def lI (x :ℤ) :ℤ := ∑ y∈Icc (max 0 (2*x-1959)) (x-1),low x y y
def pG (x :ℤ) :ℤ :=
  ∑ y∈Icc (max 1 (x-1651)) (min (3919-2*x) ((3919-x)/2)),high x y 0 0
def one (x y :ℤ) :ℤ:=high x y (2*x+y-3919) 0
def uW (x :ℤ) :ℤ := ∑ y∈Icc (max (3920-2*x) (x-1651)) ((3919-x)/2),one x y
def y5 (x :ℤ) :ℤ := ∑ y∈Icc (3920-2*x) ((3919-x)/2),one x y
theorem low0 (x r :ℤ) (hx :0≤x) (hr :max 0 (x-979)=r) :
    24*II x=delta (2*(x+1)*(x+2)-4*r^2) (-2) (-1) (-1) 1 (x+1) := by
  unfold II
  apply inner _ _ _ _ _ (by omega)
  intro y hy
  have hy :=mem_Icc.mp hy
  unfold low aoV
  rw [hr]
  linear_combination 2*twice_T (by omega :0≤x+1) - four_H (by omega :0≤y)
theorem cYR (x r l:ℤ) (hx :0≤x∧x≤1958)
    (hr :max 0 (x-979)=r) (hl:max 0 (2*x-1959)=l) :
    24*lI x=delta (4-4*r^2) 4 1 (-1) l x := by
  unfold lI
  rw [hl]
  have h₀:0≤l:= by omega
  have h₁:l≤x-1+1 := by omega
  have h:=inner (fun y=>low x y y) (4-4*r^2) 4 1 (-1) h₁ ?_
  · rw [sub_add_cancel] at h
    exact h
  · intro y hy
    have hy :=mem_Icc.mp hy
    unfold low aoV
    rw [hr]
    linear_combination 2*twice_T (by omega :0≤y+1) - four_H (by omega :0≤y)
theorem high3 (x l u:ℤ) (hx :1≤x∧x≤1856)
    (hl:max 1 (x-1651)=l) (hu:min (3919-2*x) ((3919-x)/2)=u) :
    24*pG x=delta (3845520-x*(x+2)-x%2) (-2) (-1) (-1) l (u+1) := by
  unfold pG
  rw [hl,hu]
  have h₀:1≤l:= by omega
  apply inner _ _ _ _ _ (by omega)
  intro y hy
  have hy :=mem_Icc.mp hy
  unfold high aoV
  dsimp
  simp only [sub_zero]
  linear_combination -four_H (by omega :0≤x) - four_H (by omega :0≤y)
def oneA (x :ℤ) :ℤ :=
  let n:=4899-2*x
  let v :=7838-3*x
  let w:=3919-2*x
  4*n*(n+1)-v*(v+2)-w*(w+2)-x%2-1
def oneB (x :ℤ) :ℤ:=4*(7838-3*x)-8*(4899-2*x)
private theorem high_one (x l:ℤ) (hx :1307≤x∧x≤1959)
    (hl:3920-2*x≤l) (hu:l≤(3919-x)/2+1) :
    24*(∑ y∈Icc l ((3919-x)/2),one x y) =
      delta (oneA x) (oneB x) 0 0 l ((3919-x)/2+1) := by
  apply inner _ _ _ _ _ hu
  intro y hy
  have hy :=mem_Icc.mp hy
  have hp:x-2*(2*x+y-3919)-0=7838-3*x-2*y := by ring
  have ho:y-(2*x+y-3919)-0=3919-2*x := by ring
  unfold one high oneA oneB aoV
  dsimp
  rw [hp,ho]
  have h:=four_H (by omega :0≤7838-3*x-2*y)
  have h' := four_H (by omega :0≤3919-2*x)
  rw [show (7838-3*x-2*y)%2=x%2 by omega] at h
  rw [show (3919-2*x)%2=1 by omega] at h'
  linear_combination -h-h'
theorem high4 (x l:ℤ) (hx :1307≤x∧x≤1959)
    (hl:max (3920-2*x) (x-1651)=l) :
    24*uW x=delta (oneA x) (oneB x) 0 0 l ((3919-x)/2+1) := by
  unfold uW
  rw [hl]
  exact high_one x l hx (by omega) (by omega)
theorem high5 (x :ℤ) (hx :1307≤x∧x≤1959) :
    24*y5 x=delta (oneA x) (oneB x) 0 0 (3920-2*x) ((3919-x)/2+1) :=
  high_one x _ hx (by omega) (by omega)
theorem half0 (a i:ℤ) : (a+4*i)/2=a/2+2*i:= by omega
theorem half1 (a i:ℤ) : (a+4*i+1)/2=(a+1)/2+2*i:= by omega
theorem half2 (a i:ℤ) : (2*(a+4*i)-1959)/2=a+4*i-980:= by omega
theorem half4 (a i:ℤ) : (a+4*i-1651)/2=(a-1651)/2+2*i:= by omega
theorem half5 (a i:ℤ) : (3919-2*(a+4*i)+1)/2=1960-(a+4*i) := by omega
theorem half6 (a i:ℤ) : (3919-(a+4*i))/2=(3919-a)/2-2*i:= by omega
theorem parity4 (a i:ℤ) : (a+4*i)%2=a%2 := by omega
end P6_8_1
end
section
set_option autoImplicit true
namespace P6_8_1
open Finset P5_8_2 qxVnKgd
private theorem half_neg2 (a i:ℤ) : (a-2*i+1)/2=(a+1)/2-i:= by omega
local notation "part!" a "," b "," c "," d "," v=>quarter _ _ a b c d v (by decide)
private theorem b0:kA II 0 980=0x166827d66a := by
  have h (x :ℤ) (hx :0≤x∧x≤979) :=low0 x 0 hx.1 (by omega)
  refine band_value _ _ _
    ((part! 0,56,432,640,0x591458846) ?_)
    ((part! 48,392,912,640,0x5971ac344) ?_)
    ((part! 216,968,1392,640,0x59cf4929f) ?_)
    ((part! 552,1784,1872,640,0x5a2d2f841) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half1,z10,zci,zS8]
    ring
private theorem b1 :kA II 980 979=0xd21942f432 := by
  have h (x :ℤ) (hx :980≤x∧x≤1958) :=low0 x (x-979) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0x2328a0668,0x6dee738,93744,(-896),0x3485baac61) ?_)
    ((part! 0x23441d708,0x6df9da8,93072,(-896),0x34929a6b79) ?_)
    ((part! 0x235f9d520,0x6e052c8,92400,(-896),0x349f75981e) ?_)
    ((part! 0x237b20050,0x6e10698,91728,(-896),0x346178443a) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half1,z10,zci,zS8]
    ring
private theorem b2 :kA lI 0 980=0x47e0a569f := by
  have h (x :ℤ) (hx :0≤x∧x≤979) :=cYR x 0 0 (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0,40,144,128,0x11dc0dfd2) ?_)
    ((part! 24,136,240,128,0x11eec11e7) ?_)
    ((part! 72,280,336,128,0x120182e75) ?_)
    ((part! 168,472,432,128,0x121453671) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half0,z10,zci,zS8]
    ring
private theorem b3:kA lI 980 979=0xd70c1c767:= by
  have h (x :ℤ) (hx :980≤x∧x≤1958) :=cYR x (x-979) (2*x-1959) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0x70b694f8,22932056,(-281904),640,0x35df2291f) ?_)
    ((part! 0x710dcac8,22791224,(-281424),640,0x35cc6f615) ?_)
    ((part! 0x71647728,22650632,(-280944),640,0x35b9ad79d) ?_)
    ((part! 0x71ba9a60,22510280,(-280464),640,0x35a6dd096) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half0,half2,z10,zS8]
    ring
private theorem b4 :kA pG 1 1306=0x12a8abab70c:= by
  have h (x :ℤ) (hx :1≤x∧x≤1306) :=high3 x 1 ((3919-x)/2) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0x703dd3e88,(-211540),(-234924),208,0x4ac33f2f40) ?_)
    ((part! 0x703dc2b30,(-352420),(-234708),208,0x4ab6c3adfe) ?_)
    ((part! 0x703dabc10,(-446308),(-234612),208,0x4a8e9602af) ?_)
    ((part! 0x703d895c0,(-586972),(-234396),208,0x4a8221d71f) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half6,half_neg2,z10,zci,zS8,z6y]
    ring
private theorem b5:kA pG 1307 346=0x1a3a90fab7:= by
  have h (x :ℤ) (hx :1307≤x∧x≤1652) :=high3 x 1 (3919-2*x) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0x2da670bf8,(-0x61b77b0),(-124704),1792,0x69b34cc95) ?_)
    ((part! 0x2d8e02e40,(-0x61c6a20),(-123360),1792,0x695d0a210) ?_)
    ((part! 0x2d758d738,(-0x61d5990),(-122016),1792,0x687707450) ?_)
    ((part! 0x2d5d18198,(-0x61e46c0),(-120672),1792,0x6821b17c2) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half5,z10,zci,zS8,z6y]
    ring
private theorem b6:kA pG 1653 204=0x2dffb44aa := by
  have h (x :ℤ) (hx :1653≤x∧x≤1856) :=high3 x (x-1651) (3919-2*x) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0xd73d4f68,(-0x6941688),658224,2304,0xbb5ff91e) ?_)
    ((part! 0xd598f8e0,(-0x68f0f88),659952,2304,0xb91cfdc5) ?_)
    ((part! 0xd3f5c810,(-0x68a0498),661680,2304,0xb6dd43c1) ?_)
    ((part! 0xd253f6b8,(-0x684f6d8),663408,2304,0xb4a10a06) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half4,half5,z10,zci,zS8,z6y]
    ring
private theorem b7:kA uW 1307 551=0x4d06eb1da := by
  have h (x :ℤ) (hx :1307≤x∧x≤1857) :=high4 x (3920-2*x) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 2558448,15366360,93840,(-1152),0x133eb0237) ?_)
    ((part! 5132544,15428736,92928,(-1152),0x1344d4c20) ?_)
    ((part! 10264944,15459336,92112,(-1152),0x13505f5a9) ?_)
    ((part! 12870000,15520800,91200,(-1152),0x133306dda) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,z10,zci,zS8,z6y]
    ring
private theorem b8:kA uW 1858 102=0x6213ca59:= by
  have h (x :ℤ) (hx :1858≤x∧x≤1959) :=high4 x (x-1651) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0x3499f140,(-49102608),627168,(-2304),0x195a63a6) ?_)
    ((part! 0x33df9d88,(-48791832),625488,(-2304),0x18cad95f) ?_)
    ((part! 0x3325b510,(-48477168),623712,(-2304),0x183c3a9e) ?_)
    ((part! 0x326dbeb0,(-48168072),622032,(-2304),0x17b252b6) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,z10,zci,zS8,z6y]
    ring
private theorem b9:kA y5 1307 653=0x54dcf32e1 := by
  have h (x :ℤ) (hx :1307≤x∧x≤1959) :=high5 x hx
  refine band_value _ _ _
    ((part! 2558448,15366360,93840,(-1152),0x1538a0882) ?_)
    ((part! 5132544,15428736,92928,(-1152),0x1535bbca0) ?_)
    ((part! 10264944,15459336,92112,(-1152),0x1538a6f05) ?_)
    ((part! 12870000,15520800,91200,(-1152),0x1535efeba) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,z10,zci,zS8,z6y]
    ring
theorem total1 :qxVnKgd.c1 := by
  change (0xe8816aca9c:ℤ) ≤ ∑ x∈(Icc (0:ℤ) 1958).sigma (fun q=>Icc 1 q),score 0 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (0:ℤ) 1958,II x
  rw [sum_Icc_shift]
  change _≤kA II 0 (980+979)
  rw [band_split II 0 980 979,show (0 + ↑(980:ℕ) :ℤ)=980 by decide,b0,b1] <;> decide
theorem total2 :qxVnKgd.c2 := by
  change (0x11eecc1e06:ℤ) ≤ ∑ x∈(Icc (0:ℤ) 1958).sigma (fun q=>Icc (max 0 (2*q-1959)) (q-1)),score 1 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (0:ℤ) 1958,lI x
  rw [sum_Icc_shift]
  change _≤kA lI 0 (980+979)
  rw [band_split lI 0 980 979,show (0 + ↑(980:ℕ) :ℤ)=980 by decide,b2,b3] <;> decide
theorem total3:qxVnKgd.c3:= by
  change (0x147a546f66d:ℤ) ≤ ∑ x∈(Icc (1:ℤ) 1856).sigma (fun p=>Icc (max 1 (p-1651)) (min (3919-2*p) ((3919-p)/2))),score 3 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1:ℤ) 1856,pG x
  rw [sum_Icc_shift]
  change _≤kA pG 1 (1306+(346+204))
  rw [band_split pG 1 1306 (346+204),show (1 + ↑(1306:ℕ) :ℤ)=1307 by decide,
    band_split pG 1307 346 204,show (1307 + ↑(346:ℕ) :ℤ)=1653 by decide,b4,b5,b6] <;> decide
theorem total4 :qxVnKgd.c4 := by
  change (0x532827c33:ℤ) ≤ ∑ x∈(Icc (1307:ℤ) 1959).sigma (fun p=>Icc (max (3920-2*p) (p-1651)) ((3919-p)/2)),score 4 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1307:ℤ) 1959,uW x
  rw [sum_Icc_shift]
  change _≤kA uW 1307 (551+102)
  rw [band_split uW 1307 551 102,show (1307 + ↑(551:ℕ) :ℤ)=1858 by decide,b7,b8] <;> decide
theorem total5:qxVnKgd.c5:= by
  change (0x54dcf32e1 :ℤ) ≤ ∑ x∈(Icc (1307:ℤ) 1959).sigma (fun p=>Icc (3920-2*p) ((3919-p)/2)),score 5 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1307:ℤ) 1959,y5 x
  rw [sum_Icc_shift]
  change _≤kA y5 1307 653
  rw [b9]
end P6_8_1
end
section
set_option autoImplicit true
namespace P6_8_1
theorem proof :P6_8.c1 :=
  qxVnKgd.of_children total1 total2 total3 total4 total5
end P6_8_1
end

end ZMerged_DdZZ6ou4c

end Merged_DdZZ6ou4c

-- merge9 module Z6970RankFourBank
section Merged_Z6970RankFourBank
set_option Elab.async false

section RankFourBankData
set_option autoImplicit false
namespace P2_4At6970
noncomputable section
open P2 MvPolynomial
def WedgeBounds (h : ℕ) (U V : MvPolynomial (Fin 5) K) : Prop :=
  (L - h) * U.degreeOf 3 ≤ h ∧ (L - h) * U.degreeOf 4 ≤ L ∧
    (L - h) * V.degreeOf 3 ≤ L ∧ (L - h) * V.degreeOf 4 ≤ h
structure IndependentLift {u : Words} {T : TwoActive u} (R : Relation T) where
  U : MvPolynomial (Fin 5) K
  V : MvPolynomial (Fin 5) K
  U_omits : K1_11_2.OmitsMessages U
  V_omits : K1_11_2.OmitsMessages V
  heights : U.degreeOf 0 ≤ T.height ∧ V.degreeOf 0 ≤ T.height
  bounds : WedgeBounds T.height U V
  primitive : ∀ q : MvPolynomial (Fin 2) K,
    rename (![3, 4] : Fin 2 → Fin 5) q ∣ U →
    rename (![3, 4] : Fin 2 → Fin 5) q ∣ V → IsUnit q
  content : Polynomial K
  content_ne : content ≠ 0
  graphU : K1_11_2.graph p U = Polynomial.C content * leftU R
  graphV : K1_11_2.graph p V = Polynomial.C content * leftV R
structure ReducedPair {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (A : IndependentLift R) where
  U : MvPolynomial (Fin 5) K
  V : MvPolynomial (Fin 5) K
  U_omits : K1_11_2.OmitsMessages U
  V_omits : K1_11_2.OmitsMessages V
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  U_dvd : U ∣ A.U
  V_dvd : V ∣ A.V
  relPrime : IsRelPrime U V
  height : max (U.degreeOf 0) (V.degreeOf 0) = D.height
  graphU : K1_11_2.graph p U = Polynomial.C A.content * D.U
  graphV : K1_11_2.graph p V = Polynomial.C A.content * D.V
abbrev Puncture := K1_11.Puncture
open K1_11 (sourceWeights scalarWeightY scalarWeightYS scalarWeightT
  contactLift contactWeight contactShift polynomialView scalarImages)
structure Marks (u : Words) (deleted : Finset I) (Γ : Finset K) where
  mark : ∀ γ ∈ Γ, BadMark u γ
  survives : ∀ γ (hγ : γ ∈ Γ) i, i ∈ (mark γ hγ).support → i ∉ deleted
inductive Bank
  | w22 | w22Swapped | w12 | w21 | w13 | w23 | w31 | w32 | w33 | w33Swapped
def Bank.dS : Bank → ℕ
  | .w22 | .w22Swapped | .w21 | .w23 => 2
  | .w12 | .w13 => 1
  | .w31 | .w32 | .w33 | .w33Swapped => 3
def Bank.dT : Bank → ℕ
  | .w22 | .w22Swapped | .w12 | .w32 => 2
  | .w21 | .w31 => 1
  | .w13 | .w23 | .w33 | .w33Swapped => 3
def Bank.s : Bank → ℕ
  | .w12 => 16
  | .w13 => 8
  | .w21 => 11
  | .w22 => 11
  | .w22Swapped => 10
  | .w23 => 8
  | .w31 => 7
  | .w32 => 6
  | .w33 => 6
  | .w33Swapped => 8
def Bank.t : Bank → ℕ
  | .w12 => 11
  | .w13 => 7
  | .w21 => 16
  | .w22 => 10
  | .w22Swapped => 11
  | .w23 => 6
  | .w31 => 8
  | .w32 => 8
  | .w33 => 8
  | .w33Swapped => 6
def Bank.a (b : Bank) : ℕ := b.s + 5 * b.dS
def Bank.b (b : Bank) : ℕ := b.t + 5 * (b.dT - 1)
def Bank.E (b : Bank) : ℕ := b.a + b.b
def Bank.M (b : Bank) : ℕ := (2 * 131071 - 1) * (b.E - 1) + 1
def Bank.zeroFee (b : Bank) : ℕ := b.a + p * b.b
abbrev nodeCut := K1_11.nodeCut
def Bank.relationBounds (b : Bank) (H : ℕ) : Fin 4 → ℕ := ![131071 + H, 1, b.dS, b.dT]
structure ContactInput (u : Words) {deleted : Finset I} (P : Puncture deleted)
    (b : Bank) (H : ℕ) where
  L : MvPolynomial (Fin 5) K
  L_ne : L ≠ 0
  degrees : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = b.relationBounds H j
  order_one : ∀ i : Fin P.N,
    (contactLift contactWeight
      (contactShift (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
        (u 0 (P.index i) ^ p) (u 1 (P.index i) ^ p) L)).natTrailingDegree = 1
  numerator : MvPolynomial (Fin 4) K
  denominator : MvPolynomial (Fin 4) K
  denominator_ne : denominator ≠ 0
  linear : polynomialView L =
    Polynomial.C denominator * Polynomial.X - Polynomial.C numerator
  primitive : (Polynomial.C denominator * Polynomial.X - Polynomial.C numerator).IsPrimitive
  numerator_Y : numerator.weightedTotalDegree scalarWeightY ≤ 1
  denominator_Y : denominator.weightedTotalDegree scalarWeightY ≤ 0
  numerator_S : numerator.weightedTotalDegree scalarWeightYS ≤ b.dS
  denominator_S : denominator.weightedTotalDegree scalarWeightYS ≤ b.dS
  numerator_T : numerator.weightedTotalDegree scalarWeightT ≤ b.dT
  denominator_T : denominator.weightedTotalDegree scalarWeightT ≤ b.dT - 1
abbrev scalarWeightTotal := K1_11.scalarWeightTotal
structure Annihilator {u : Words} {deleted : Finset I} {Γ : Finset K}
    (F : Marks u deleted Γ) (b : Bank) where
  Q : MvPolynomial (Fin 4) K
  nonzero : Q ≠ 0
  degreeY : Q.weightedTotalDegree scalarWeightY ≤ 5
  degreeS : Q.weightedTotalDegree scalarWeightYS ≤ b.a
  degreeT : Q.weightedTotalDegree scalarWeightT ≤ b.b
  degreeTotal : Q.weightedTotalDegree scalarWeightTotal ≤ b.E
  vanishes : ∀ γ (hγ : γ ∈ Γ),
    aeval (scalarImages (F.mark γ hγ).decoder γ (γ ^ p)) Q = 0
structure TaylorChart (u : Words) {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} (F : Marks u deleted Γ) (b : Bank) (Λ : Finset K) where
  subset : Λ ⊆ Γ
  equation : MvPolynomial (Fin 3) Frac
  equation_ne : equation ≠ 0
  equation_degree : equation.totalDegree ≤ b.E
  numerator : Polynomial (MvPolynomial (Fin 3) Frac)
  numerator_degree : numerator.natDegree ≤ 131071
  denominator : MvPolynomial (Fin 3) Frac
  cut_degree : ∀ i, (nodeCut u P numerator denominator i).totalDegree ≤ b.M
  point : K → Fin 3 → Frac
  slope : ∀ γ ∈ Λ, point γ 1 = algebraMap K Frac γ
  on_equation : ∀ γ ∈ Λ, MvPolynomial.eval (point γ) equation = 0
  regular : ∀ γ ∈ Λ, MvPolynomial.eval (point γ) denominator ≠ 0
  reconstruction : ∀ γ (hγ : γ ∈ Λ),
    numerator.map (MvPolynomial.eval (point γ)) =
      Polynomial.C (MvPolynomial.eval (point γ) denominator) *
        (F.mark γ (subset hγ)).decoder.map (algebraMap K Frac)
end
end P2_4At6970
end RankFourBankData
section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace P2_4At6970
noncomputable section
open P2 MvPolynomial
open K1_11_3 (SimpleRoot derivativeChart exists_simple_derivative_at_root)
open K1_11_3 (exceptions specializeY yView_degree specializeY_eval specializeY_iterate specializeY_derivative)
open K1_11_3 (centerPoint atCenter atCenter_degree numerator numerator_degree denominator eval_atCenter pderiv_atCenter numerator_eval_degree denominator_degree reconstruct natDegree_le_of_degree_lt_succ derivativeChart_degree)
theorem assign {u : Words} {deleted : Finset I} {Γ : Finset K}
    {F : Marks u deleted Γ} {b : Bank} (A : Annihilator F b) :
    ∃ (exceptional : Finset K) (charts : Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ, γ ∈ exceptional ∨ ∃ j, γ ∈ charts j) ∧
      ∀ j, ∃ hsub : charts j ⊆ Γ, ∀ γ (hγ : γ ∈ charts j),
        SimpleRoot (derivativeChart A.Q j) (F.mark γ (hsub hγ)).decoder γ (γ ^ p) := by
  classical
  obtain ⟨exceptional, hfee, hex⟩ := exceptions A.Q A.nonzero p b.a b.b (by decide)
    (by cases b <;> decide) A.degreeS A.degreeT Γ
  have hassign (γ : K) (hγ : γ ∈ Γ) (hn : γ ∉ exceptional) :
      ∃ j : Fin 5, SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p) := by
    let f := specializeY A.Q γ (γ ^ p)
    have hdeg : f.natDegree ≤ 5 :=
      (Polynomial.natDegree_map_le).trans ((yView_degree A.Q).le.trans A.degreeY)
    have hroot : f.IsRoot (F.mark γ hγ).decoder :=
      (specializeY_eval A.Q _ γ (γ ^ p)).trans (A.vanishes γ hγ)
    obtain ⟨j, hj, hz, hnz⟩ := exists_simple_derivative_at_root p 5 f
      (hex γ hγ hn) hdeg (by decide) _ hroot
    refine ⟨⟨j,hj⟩, ?_, ?_⟩
    · rw [← specializeY_eval, specializeY_iterate]
      exact hz
    · rw [← specializeY_eval, specializeY_derivative, specializeY_iterate]
      exact hnz
  let charts (j : Fin 5) := Γ.filter fun γ =>
    ∃ hγ : γ ∈ Γ, SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p)
  refine ⟨exceptional, charts, hfee, ?_, ?_⟩
  · intro γ hγ
    by_cases he : γ ∈ exceptional
    · exact Or.inl he
    · obtain ⟨j,hj⟩ := hassign γ hγ he
      exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨hγ, hγ, hj⟩⟩
  · intro j
    refine ⟨fun _ hγ => (Finset.mem_filter.mp hγ).1, ?_⟩
    intro γ hγ
    obtain ⟨_, h⟩ := (Finset.mem_filter.mp hγ).2
    exact h
private theorem build_chart
    {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} (F : Marks u deleted Γ) (b : Bank)
    (Λ : Finset K) (hsub : Λ ⊆ Γ) (hne : Λ.Nonempty)
    (G : MvPolynomial (Fin 4) K) (hG : G.weightedTotalDegree scalarWeightTotal ≤ b.E)
    (hroot : ∀ γ (hγ : γ ∈ Λ),
      SimpleRoot G (F.mark γ (hsub hγ)).decoder γ (γ ^ p)) :
    Nonempty (TaylorChart u P F b Λ) := by
  classical
  let point (γ : K) : Fin 3 → Frac := if h : γ ∈ Λ then
    centerPoint (F.mark γ (hsub h)).decoder γ (γ ^ p) else fun _ => 0
  have hpnt (γ : K) (hγ : γ ∈ Λ) :
      point γ = centerPoint (F.mark γ (hsub hγ)).decoder γ (γ ^ p) := by
    simp [point, hγ]
  refine ⟨{
    subset := hsub
    equation := atCenter G
    equation_ne := ?_
    equation_degree := (atCenter_degree G).trans hG
    numerator := K1_11_3.numerator G 131071
    numerator_degree := numerator_degree _ _
    denominator := K1_11_3.denominator G 131071
    cut_degree := ?_
    point := point
    slope := fun γ hγ => by rw [hpnt γ hγ]; rfl
    on_equation := fun γ hγ => by rw [hpnt γ hγ, eval_atCenter, (hroot γ hγ).1, map_zero]
    regular := ?_
    reconstruction := ?_ }⟩
  · obtain ⟨γ, hγ⟩ := hne
    have hn := (hroot γ hγ).2
    intro hz
    apply hn
    apply (IsFractionRing.injective (Polynomial K) Frac)
    rw [map_zero, ← eval_atCenter, ← pderiv_atCenter, hz, map_zero, map_zero]
  · intro i
    unfold nodeCut
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact numerator_eval_degree K1_11_3_1.proof G 131071 b.E (by cases b <;> decide) hG _
    · apply (totalDegree_mul _ _).trans
      have ha : (C (σ := Fin 3) (algebraMap K Frac (u 0 (P.index i))) +
          MvPolynomial.X 1 * C (algebraMap K Frac (u 1 (P.index i)))).totalDegree ≤ 1 := by
        exact (totalDegree_add _ _).trans (max_le (by simp)
          ((totalDegree_mul _ _).trans (by simp)))
      exact Nat.add_le_add (denominator_degree G 131071 b.E hG) ha
  · intro γ hγ
    rw [hpnt γ hγ, K1_11_3.denominator, map_pow, eval_atCenter]
    exact pow_ne_zero _ (fun h => (hroot γ hγ).2
      ((IsFractionRing.injective (Polynomial K) Frac) (h.trans (map_zero _).symm)))
  · intro γ hγ
    rw [hpnt γ hγ]
    apply reconstruct K1_11_3_2.proof
    · exact natDegree_le_of_degree_lt_succ (F.mark γ (hsub hγ)).degree
    · exact (hroot γ hγ).1
    · intro n hn
      have pp := CharP.char_is_prime_of_two_le K p (by decide)
      intro hz
      have hn' := pp.dvd_factorial.mp ((CharP.cast_eq_zero_iff K p _).mp hz)
      exact (not_lt_of_ge (hn'.trans hn)) (by decide)
theorem chart_cover {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} {F : Marks u deleted Γ} {b : Bank} (A : Annihilator F b) :
    ∃ (exceptional : Finset K) (charts : Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ, γ ∈ exceptional ∨ ∃ j, γ ∈ charts j) ∧
      ∀ j, charts j = ∅ ∨ Nonempty (TaylorChart u P F b (charts j)) := by
  obtain ⟨exceptional, charts, hfee, hcover, hcharts⟩ := assign A
  refine ⟨exceptional, charts, hfee, hcover, fun j => ?_⟩
  rcases (charts j).eq_empty_or_nonempty with he | hn
  · exact Or.inl he
  · obtain ⟨hsub, hroot⟩ := hcharts j
    exact Or.inr (build_chart P F b (charts j) hsub hn (derivativeChart A.Q j)
      ((derivativeChart_degree A.Q j).trans A.degreeTotal) hroot)
end
end P2_4At6970
end
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace P2_4At6970
open P2 Finset
open K1_11 (V J)
open P0_7 (countRow gradeRow count grade contactRow V_affine rational_fee)
open P1_4 (dims_5_16_10 dims_4_15_8 jets_4_16_10 jets_3_15_8 dims_5_8_7 dims_4_7_4 jets_4_8_7 jets_3_7_4 dims_5_10_16 dims_4_8_15 jets_4_10_16 jets_3_8_15 dims_5_11_10 dims_4_9_8 jets_4_11_10 jets_3_9_8 dims_5_8_6 dims_4_6_3 jets_4_8_6 jets_3_6_3 dims_5_7_8 dims_4_4_7 jets_4_7_8 jets_3_4_7 dims_5_6_8 dims_4_3_6 jets_4_6_8 jets_3_3_6 dims_4_3_5 jets_3_3_5)
theorem dims_5_10_11 : count 5 10 11 = 2002 ∧ grade 5 10 11 = 6174 := by
  constructor
  · have r0 : countRow 5 10 11 0 = 627 := by decide
    have r1 : countRow 5 10 11 1 = 500 := by decide
    have r2 : countRow 5 10 11 2 = 378 := by decide
    have r3 : countRow 5 10 11 3 = 264 := by decide
    have r4 : countRow 5 10 11 4 = 161 := by decide
    have r5 : countRow 5 10 11 5 = 72 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
  · change (∑ i ∈ range 6, gradeRow 5 10 11 i) = 6174
    have r0 : gradeRow 5 10 11 0 = 1375 := by decide
    have r1 : gradeRow 5 10 11 1 = 1400 := by decide
    have r2 : gradeRow 5 10 11 2 = 1278 := by decide
    have r3 : gradeRow 5 10 11 3 = 1040 := by decide
    have r4 : gradeRow 5 10 11 4 = 721 := by decide
    have r5 : gradeRow 5 10 11 5 = 360 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, r5, zero_add]
theorem jets_4_10_11 : J 4 10 11 = 2301 := by
  change (∑ i ∈ range 4, contactRow 4 10 11 i) = 2301
  have r0 : contactRow 4 10 11 0 = 1210 := by decide
  have r1 : contactRow 4 10 11 1 = 680 := by decide
  have r2 : contactRow 4 10 11 2 = 315 := by decide
  have r3 : contactRow 4 10 11 3 = 96 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, zero_add]
theorem dims_4_8_9 : count 4 8 9 = 985 ∧ grade 4 8 9 = 2419 := by
  constructor
  · have r0 : countRow 4 8 9 0 = 360 := by decide
    have r1 : countRow 4 8 9 1 = 272 := by decide
    have r2 : countRow 4 8 9 2 = 189 := by decide
    have r3 : countRow 4 8 9 3 = 114 := by decide
    have r4 : countRow 4 8 9 4 = 50 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 8 9 i) = 2419
    have r0 : gradeRow 4 8 9 0 = 630 := by decide
    have r1 : gradeRow 4 8 9 1 = 640 := by decide
    have r2 : gradeRow 4 8 9 2 = 553 := by decide
    have r3 : gradeRow 4 8 9 3 = 396 := by decide
    have r4 : gradeRow 4 8 9 4 = 200 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_3_8_9 : J 3 8 9 = 806 := by
  change (∑ i ∈ range 3, contactRow 3 8 9 i) = 806
  have r0 : contactRow 3 8 9 0 = 504 := by decide
  have r1 : contactRow 3 8 9 1 = 232 := by decide
  have r2 : contactRow 3 8 9 2 = 70 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
theorem dims_4_5_3 : count 4 5 3 = 175 ∧ grade 4 5 3 = 364 := by
  constructor
  · have r0 : countRow 4 5 3 0 = 60 := by decide
    have r1 : countRow 4 5 3 1 = 50 := by decide
    have r2 : countRow 4 5 3 2 = 36 := by decide
    have r3 : countRow 4 5 3 3 = 21 := by decide
    have r4 : countRow 4 5 3 4 = 8 := by decide
    simp only [count, sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
  · change (∑ i ∈ range 5, gradeRow 4 5 3 i) = 364
    have r0 : gradeRow 4 5 3 0 = 60 := by decide
    have r1 : gradeRow 4 5 3 1 = 100 := by decide
    have r2 : gradeRow 4 5 3 2 = 100 := by decide
    have r3 : gradeRow 4 5 3 3 = 72 := by decide
    have r4 : gradeRow 4 5 3 4 = 32 := by decide
    simp only [sum_range_succ, sum_range_zero, r0, r1, r2, r3, r4, zero_add]
theorem jets_3_5_3 : J 3 5 3 = 191 := by
  change (∑ i ∈ range 3, contactRow 3 5 3 i) = 191
  have r0 : contactRow 3 5 3 0 = 120 := by decide
  have r1 : contactRow 3 5 3 1 = 55 := by decide
  have r2 : contactRow 3 5 3 2 = 16 := by decide
  simp only [sum_range_succ, sum_range_zero, r0, r1, r2, zero_add]
end P2_4At6970
end
section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace P2_4At6970
noncomputable section
open MvPolynomial
open P2 (heightCap)
open K1_11 (V J filtered filteredMul filteredMul_injective mem_filteredMul_range_iff
  sourceWeights sourceBounds source_filtered_finrank JetSpace jetSpace_finrank sourceToJet
  contactShift contactLift contactWeight contactShift_parameter_weights
  truncated_mul_mem_jet contact_product_not_high_order
  jetSpace_support_bound)
open K1_11 (exists_kernel_outside)
abbrev Multipliers (F : Type*) [Field F] (b : Bank) := JetSpace F 2 (b.s - b.dS) (b.t - b.dT)
variable {F : Type*} [Field F]
structure ContactData (N : ℕ) (L : MvPolynomial (Fin 5) F) (b : Bank) where
  x : Fin N → F
  first : Fin N → F
  firstSlope : Fin N → F
  second : Fin N → F
  secondSlope : Fin N → F
  nonzero : L ≠ 0
  degreeS : L.weightedTotalDegree (sourceWeights 1 2) ≤ b.dS
  degreeT : L.weightedTotalDegree (sourceWeights 1 3) ≤ b.dT
  order_one : ∀ i, (contactLift contactWeight
    (contactShift (x i) (first i) (firstSlope i) (second i) (secondSlope i) L)).natTrailingDegree = 1
variable {N : ℕ} {L : MvPolynomial (Fin 5) F} {b : Bank} {H : ℕ} (D : ContactData N L b)
def ContactData.shifted (i : Fin N) (Q : MvPolynomial (Fin 5) F) :=
  contactShift (D.x i) (D.first i) (D.firstSlope i) (D.second i) (D.secondSlope i) Q
private theorem shifted_S (i : Fin N) :
    (D.shifted i L).weightedTotalDegree (sourceWeights 1 2) ≤ b.dS := by
  apply (contactShift_parameter_weights _ _ _ _ _ L).1.trans
  exact D.degreeS
private theorem shifted_T (i : Fin N) :
    (D.shifted i L).weightedTotalDegree (sourceWeights 1 3) ≤ b.dT := by
  apply (contactShift_parameter_weights _ _ _ _ _ L).2.trans
  exact D.degreeT
private theorem shifted_ne (i : Fin N) : D.shifted i L ≠ 0 := by
  intro hz
  have hh := D.order_one i
  change (contactLift contactWeight (D.shifted i L)).natTrailingDegree = 1 at hh
  simp [hz] at hh
private theorem bank_s (b : Bank) : b.s - b.dS + b.dS = b.s := by cases b <;> rfl
private theorem bank_t (b : Bank) : b.t - b.dT + b.dT = b.t := by cases b <;> rfl
def localMultiply (i : Fin N) : Multipliers F b →ₗ[F] JetSpace F 3 b.s b.t where
  toFun Q := ⟨weightedTruncation contactWeight 4 (D.shifted i L * Q.val), by
    simpa only [bank_s, bank_t] using
      truncated_mul_mem_jet 2 (b.s-b.dS) (b.t-b.dT) b.dS b.dT (D.shifted i L)
        (shifted_S D i) (shifted_T D i) Q⟩
  map_add' Q R := by apply Subtype.ext; simp [mul_add]
  map_smul' a Q := by apply Subtype.ext; simp
private theorem localMultiply_injective (i : Fin N) :
    Function.Injective (localMultiply D i) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro Q hQ
  by_contra hn
  have hprod : weightedTruncation contactWeight 4 (D.shifted i L * Q.val) = 0 :=
    congrArg (fun x : JetSpace F 3 b.s b.t => x.val) hQ
  have hhigh := (weightedTruncation_eq_zero_iff _ _ _).mp hprod
  have hQn : Q.val ≠ 0 := fun hz => hn (Subtype.ext hz)
  exact contact_product_not_high_order contactWeight 4 (D.shifted i L) Q.val
    (D.order_one i) (shifted_ne D i) hQn (jetSpace_support_bound _ _ _ Q) hhigh
abbrev LocalSpace (i : Fin N) :=
  (JetSpace F 3 b.s b.t) ⧸ LinearMap.range (localMultiply D i)
theorem local_finrank (i : Fin N) :
    Module.finrank F (LocalSpace D i) = J 4 b.s b.t - J 3 (b.s-b.dS) (b.t-b.dT) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (localMultiply D i))
  rw [LinearMap.finrank_range_of_inj (localMultiply_injective D i), jetSpace_finrank,
    jetSpace_finrank] at hq
  change Module.finrank F (LocalSpace D i) + J 3 (b.s-b.dS) (b.t-b.dT) = J 4 b.s b.t at hq
  omega
end
end P2_4At6970
end
section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace P2_4At6970
noncomputable section
open P2 FrobeniusLocator MvPolynomial
open K1_11 (V J contactLift contactWeight contactShift
  contactLift_X_pow_dvd_iff
  contactDecoderImages_vanish decoder_contact_composition decoder_eval_degree
  eq_zero_of_many_contacts decoder_contact_multiplicity decoderImages contactDecoderImages
  sourceWeights mem_filtered correctOn nodes_injective indexedSupport indexedSupport_card
  mem_indexedSupport scalarWeightY scalarWeightYS scalarWeightT scalarEliminant
  scalarEliminant_ne_zero polynomialView_source_coefficients clearedEval_weight_bound
  polynomialView scalarEliminant_annihilates)
open K1_11 (scalar_total_weight_le)
variable {u : Words} {deleted : Finset I} {P : Puncture deleted} {b : Bank} {H : ℕ}
    (D : ContactInput u P b H)
def ContactInput.shifted (_D : ContactInput u P b H) (i : Fin P.N) (Q : MvPolynomial (Fin 5) K) :=
  contactShift (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
    (u 0 (P.index i) ^ p) (u 1 (P.index i) ^ p) Q
def asContactData : ContactData P.N D.L b where
  x := P.nodes
  first := fun i => u 0 (P.index i)
  firstSlope := fun i => u 1 (P.index i)
  second := fun i => u 0 (P.index i) ^ p
  secondSlope := fun i => u 1 (P.index i) ^ p
  nonzero := D.L_ne
  degreeS := le_of_eq (D.degrees 2)
  degreeT := le_of_eq (D.degrees 3)
  order_one := D.order_one
theorem contact_order_one_mem {σ : Type*} (v : σ → ℕ) (L : MvPolynomial σ K)
    (hL : (contactLift v L).natTrailingDegree = 1) : L ∈ restrictWeightedOrder v 1 := by
  apply (contactLift_X_pow_dvd_iff v 1 L).mp
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
  omega
theorem mark_degree {u : Words} {γ : K} (M : BadMark u γ) :
    M.decoder.natDegree ≤ 131071 := by
  apply Polynomial.natDegree_le_of_degree_le
  exact Order.le_of_lt_succ (show M.decoder.degree < (131072 : ℕ) from M.degree)
theorem correctOn_mark {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {γ : K} (M : BadMark u γ) :
    correctOn u P M.decoder (M.decoder.map twist) γ (γ ^ p) (indexedSupport P M.support) := by
  intro i hi
  have h := M.hits (P.index i) ((mem_indexedSupport P M.support i).mp hi)
  refine ⟨h, ?_⟩
  change (M.decoder.map twist).eval (node (P.index i)) =
    u 0 (P.index i) ^ p + γ ^ p * u 1 (P.index i) ^ p
  rw [Strata.eval_coefficient_map twist M.decoder _ (Native.native_domain_fixed (P.index i)), h]
  simp only [map_add, map_mul, P0.twist, frobenius_def]
theorem bank_cancel (b : Bank) : 1 + (b.dT - 1) = b.dT := by cases b <;> rfl
end
end P2_4At6970
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace P2_4At6970
noncomputable section
open P2 MvPolynomial
open scoped BigOperators
open K1_11 (indexedSupport mem_indexedSupport indexedSupport_card nodes_injective)
open K1_11 (ncard_inter_filter surface_count_with_terminal)
open K1_11 (seed_eq_of_mismatch)
variable {u : Words} {deleted : Finset I} {P : Puncture deleted}
  {Γ Λ : Finset K} {F : Marks u deleted Γ} {b : Bank}
private theorem pencil_bad_count (hsub : Λ ⊆ Γ) (P₀ P₁ : Polynomial K)
    (h₀ : P₀.degree < (131072 : ℕ)) (h₁ : P₁.degree < (131072 : ℕ))
    (pencil : ∀ γ (hγ : γ ∈ Λ),
      (F.mark γ (hsub hγ)).decoder = P₀ + Polynomial.C γ * P₁) :
    Λ.card ≤ P.N := by
  classical
  have mismatch (γ : Λ) :
      ∃ i : Fin P.N,
        (P₀.eval (P.nodes i) ≠ u 0 (P.index i) ∨ P₁.eval (P.nodes i) ≠ u 1 (P.index i)) ∧
        P₀.eval (P.nodes i) + (γ : K) * P₁.eval (P.nodes i) =
          u 0 (P.index i) + (γ : K) * u 1 (P.index i) := by
    let M := F.mark γ (hsub γ.property)
    obtain ⟨idx, hi, hm⟩ :
        ∃ idx ∈ M.support, P₀.eval (node idx) ≠ u 0 idx ∨ P₁.eval (node idx) ≠ u 1 idx := by
      by_contra hn
      push Not at hn
      exact M.nonjoint ⟨⟨P₀, h₀, fun j hj => (hn j hj).1⟩, ⟨P₁, h₁, fun j hj => (hn j hj).2⟩⟩
    obtain ⟨i, rfl⟩ := (P.retained idx).mpr (F.survives γ (hsub γ.property) idx hi)
    refine ⟨i, hm, ?_⟩
    have hh := M.hits (P.index i) hi
    change (F.mark (γ : K) (hsub γ.property)).decoder.eval (P.nodes i) = _ at hh
    simpa only [pencil _ γ.property, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] using hh
  let f : Λ → Fin P.N := fun γ => Classical.choose (mismatch γ)
  have hf : Function.Injective f := by
    intro γ δ he
    apply Subtype.ext
    obtain ⟨hm, hγ⟩ := Classical.choose_spec (mismatch γ)
    have hδ := (Classical.choose_spec (mismatch δ)).2
    change f γ = f δ at he
    change
      (P₀.eval (P.nodes (f γ)) ≠ u 0 (P.index (f γ)) ∨
        P₁.eval (P.nodes (f γ)) ≠ u 1 (P.index (f γ))) at hm
    change P₀.eval (P.nodes (f γ)) + (γ : K) * P₁.eval (P.nodes (f γ)) =
      u 0 (P.index (f γ)) + (γ : K) * u 1 (P.index (f γ)) at hγ
    change P₀.eval (P.nodes (f δ)) + (δ : K) * P₁.eval (P.nodes (f δ)) =
      u 0 (P.index (f δ)) + (δ : K) * u 1 (P.index (f δ)) at hδ
    rw [← he] at hδ
    exact seed_eq_of_mismatch (F := K) hγ hδ hm
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
variable (chart : TaylorChart u P F b Λ)
theorem chart_cut_iff (γ : K) (hγ : γ ∈ Λ) (i : Fin P.N) :
    MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0 ↔
      (F.mark γ (chart.subset hγ)).decoder.eval (P.nodes i) =
        u 0 (P.index i) + γ * u 1 (P.index i) := by
  let val := MvPolynomial.eval (chart.point γ)
  let x := algebraMap K Frac (P.nodes i)
  change val (nodeCut u P chart.numerator chart.denominator i) = 0 ↔ _
  have heval := Polynomial.eval_map_apply val (C x) (p := chart.numerator)
  unfold nodeCut
  change val (chart.numerator.eval (C x) - _) = 0 ↔ _
  rw [map_sub, ← heval]
  change (chart.numerator.map val).eval (val (C x)) - _ = 0 ↔ _
  rw [show val (C x) = x by simp [val], show chart.numerator.map val = _ from chart.reconstruction γ hγ]
  rw [Polynomial.eval_mul, Polynomial.eval_C, show x = algebraMap K Frac (P.nodes i) from rfl,
    Polynomial.eval_map_apply, map_mul, map_add, map_mul]
  simp only [val, eval_C, eval_X, chart.slope γ hγ]
  rw [← map_mul, ← map_add, sub_eq_zero]
  constructor
  · intro h
    exact (algebraMap K Frac).injective (mul_left_cancel₀ (chart.regular γ hγ) h)
  · intro h
    rw [h]
theorem chart_persistent (J : Ideal (MvPolynomial (Fin 3) Frac)) (W : Finset K) (hW : W ⊆ Λ)
    (hzero : ∀ γ ∈ W, chart.point γ ∈ zeroLocus Frac J)
    (hpersist : 131072 ≤ {i | nodeCut u P chart.numerator chart.denominator i ∈ J}.ncard) :
    W.card ≤ P.N := by
  classical
  let keep := Finset.univ.filter fun i => nodeCut u P chart.numerator chart.denominator i ∈ J
  have hk : 131072 ≤ keep.card := by
    rw [← Set.ncard_coe_finset]
    exact hpersist.trans_eq (congrArg Set.ncard (by ext i; simp [keep]))
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk
  let P₀ := Lagrange.interpolate S P.nodes (fun i => u 0 (P.index i))
  let P₁ := Lagrange.interpolate S P.nodes (fun i => u 1 (P.index i))
  have hinj : Set.InjOn P.nodes (S : Set (Fin P.N)) := nodes_injective.injOn
  have hd₀ : P₀.degree < (131072 : ℕ) := by
    simpa only [P₀, hcard] using Lagrange.degree_interpolate_lt (fun i => u 0 (P.index i)) hinj
  have hd₁ : P₁.degree < (131072 : ℕ) := by
    simpa only [P₁, hcard] using Lagrange.degree_interpolate_lt (fun i => u 1 (P.index i)) hinj
  apply pencil_bad_count (P := P) (F := F) (fun _ hg => chart.subset (hW hg)) P₀ P₁ hd₀ hd₁
  intro γ hγ
  let M := F.mark γ (chart.subset (hW hγ))
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hinj
  · rw [hcard]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (mark_degree M)))
  · rw [hcard]
    have hm : (Polynomial.C γ * P₁).degree ≤ P₁.degree := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := γ)) P₁.degree
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd₀ (hm.trans_lt hd₁))
  · intro i hi
    have hcut : nodeCut u P chart.numerator chart.denominator i ∈ J := (Finset.mem_filter.mp (hS hi)).2
    have hz : MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0 :=
      hzero γ hγ _ hcut
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact (chart_cut_iff chart γ (hW hγ) i).mp hz |>.trans (by
      rw [Lagrange.eval_interpolate_at_node _ hinj hi, Lagrange.eval_interpolate_at_node _ hinj hi])
end
end P2_4At6970
end

end Merged_Z6970RankFourBank
