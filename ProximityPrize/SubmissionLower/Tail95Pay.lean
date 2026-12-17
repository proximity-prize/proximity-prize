import ProximityPrize.SubmissionLower.Tail95Mixed
import ProximityPrize.SubmissionLower.Band108
import ProximityPrize.SubmissionLower.Solve12Profile
import ProximityPrize.SubmissionLower.Critical01
import ProximityPrize.SubmissionLower.Pressure88

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Row extend Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6977.HigherDetect (sym_iff)
open Proof07 (Eligible dot)
open Part41 (bank ch clip residual chart mass through mem_through)
open Pass86
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

variable {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
  {H:Head w} {f:Jets}

open MvPolynomial
open Koala6978.Jet4.Subcase2b (orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_mem_symPow orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_mul orderAtPrimeGen)
open Koala6977.HigherDetect (Sym pderiv_sym)
open Koala6978.Jet4.Subcase2bCore

private theorem truncate95 (W f:Jets) (n:ℕ) (hn:¬ f^n ∣ W) :
    ∃ a<n, ∃g:Jets, W=f^a*g ∧ ¬ f∣g:=by
  induction n with
  | zero=>simp at hn
  | succ n ih=>
    by_cases h:f^n ∣ W
    · obtain ⟨g,hg⟩:=h
      refine ⟨n,Nat.lt_succ_self _,g,hg,?_⟩
      rintro ⟨q,hq⟩
      apply hn
      exact ⟨q,by rw [hg,hq,pow_succ,mul_assoc]⟩
    obtain ⟨a,ha,hh⟩:=ih h
    exact ⟨a,ha.trans (Nat.lt_succ_self _),hh⟩

private theorem small_order95 {P:Surface} [P.IsPrime] (df:pderiv 3 f ≠ 0)
    (hd:orderAtPrimeGen P (pderiv 3 f)=0) : orderAtPrimeGen P f ≤ 1:=by
  by_contra! h
  have hh:Sym P (1+1) f:=Ideal.pow_le_pow_right (show 2≤orderAtPrimeGen P f by omega)
    (orderAtPrimeGen_mem_symPow P f)
  have he:=orderAtPrimeGen_ge_of_mem_symPow P 1 _ df (pderiv_sym 3 hh)
  omega

private theorem pow95 {P:Surface} [P.IsPrime] (ht:P.height=2)
    (hf:f≠0) (a:ℕ):orderAtPrimeGen P (f^a)=a*orderAtPrimeGen P f:=by
  induction a with
  | zero=>
    rw [pow_zero,zero_mul]
    exact orderAtPrimeGen_zero_of_not_mem P (Ideal.IsPrime.one_notMem ‹P.IsPrime›)
  | succ a ih=>
    rw [pow_succ,orderAtPrimeGen_mul P ht (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]

private theorem lift95 (D:Proof07.Retained hm) {k a:ℕ} {g:Jets}
    (branches:∀ P∈D.T,Branch w P)
    (hf:f≠0) (df:pderiv 3 f ≠ 0) (hg:g≠0)
    (hw:f^a*g∈Part21.U w k) (P:Surface) (hP:P∈D.T):
    k-3-a ≤ D.data.v P g + (k-3-a)*D.data.v P (pderiv 3 f):=by
  letI:P.IsPrime:=(branches P hP).prime
  change k-3-a ≤ orderAtPrimeGen0 P g + (k-3-a)*orderAtPrimeGen0 P (pderiv 3 f)
  rw [orderAtPrimeGen0_of_isPrime,orderAtPrimeGen0_of_isPrime]
  by_cases hd:orderAtPrimeGen P (pderiv 3 f)=0
  · have hs:Sym P (k-3) (f^a*g):=sym_iff.mpr ((branches P hP).retains.span (branches P hP).prime k hw)
    have h:=orderAtPrimeGen_ge_of_mem_symPow P _ _ (mul_ne_zero (pow_ne_zero _ hf) hg) hs
    rw [orderAtPrimeGen_mul P (branches P hP).height (pow_ne_zero _ hf) hg,
      pow95 (branches P hP).height hf] at h
    have le:=Nat.mul_le_mul_left a (small_order95 df hd)
    omega
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd)) (Nat.le_add_left _ _)

private theorem accounting95 (D:Proof07.Retained hm) {k a:ℕ} {g:Jets}
    (branches:∀ P∈D.T,Branch w P)
    (hf:f≠0) (df:pderiv 3 f ≠ 0) (hg:g≠0)
    (hw:f^a*g∈Part21.U w k):
    (k-3-a)*(1920*mass D.data D.data.T f) ≤
      (1920*(∑ i∈through D.data f,D.data.v i f * D.data.v i g * D.data.w i))
      +(k-3-a)*(1920*(∑ i∈through D.data f,D.data.v i f * D.data.v i (pderiv 3 f) * D.data.w i)):=by
  rw [←Part41.mass_through D.data f,mul_left_comm (k-3-a) 1920,mul_left_comm (k-3-a) 1920,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold mass
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi=>?_
  have h:=lift95 D branches hf df hg hw i ((mem_through D.data).mp hi).1
  simpa only [Nat.mul_add,Nat.add_mul,mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_right (D.data.w i) (Nat.mul_le_mul_left (D.data.v i f) h)

private theorem db95 (f:Jets):
    InBox (shape4 (pderiv 3 f)) (shape4 f):=by
  unfold InBox
  rw [shape4_b_eq,shape4_j_eq,shape4_t_eq,shape4_b_eq,shape4_j_eq,shape4_t_eq]
  exact ⟨weightedTotalDegree_pderiv_le _ 3 f,weightedTotalDegree_pderiv_le _ 3 f,
    weightedTotalDegree_pderiv_le _ 3 f⟩

theorem hot_price95 (D:Proof07.Retained hm) (branches:∀ P∈D.T,Branch w P)
    (hf:Irreducible f) (ht:0<(shape4 f).t) (hp:(shape4 f).t<K1.p)
    (h:Tail95.Hot (shape4 f).b (shape4 f).j) :
    1920*mass D.data D.T f ≤ Tail95.fee (shape4 f).b (shape4 f).j:=by
  let b:=(shape4 f).b
  let j:=(shape4 f).j
  by_contra! hbad
  have hd:∀ k,∀ W∈Part21.U w k,f^(Tail95.force b j k)∣W:=by
    intro k W hw
    by_contra bad
    obtain ⟨a,ha,g,rfl,hg⟩:=truncate95 W f _ bad
    have gn:g≠0:=fun he=>hg (he.symm ▸ dvd_zero _)
    have hc:InBox (Part42.caps (f^a*g)) Part41.bank:=(source w).box k _ hw
    rw [Part42.caps_mul (pow_ne_zero _ hf.ne_zero) gn,Part42.caps_pow hf.ne_zero] at hc
    change InBox (((shape4 f).scale a).plus (shape4 g)) Part41.bank at hc
    have hb:a*b+(shape4 g).b≤32160:=hc.1
    have hj:a*j+(shape4 g).j≤13920:=hc.2.1
    obtain ⟨hlt,limit⟩:=Tail95.loss h (show a*j≤13920 by omega) ha
    obtain ⟨hb₀,hb₁,hj₀,hj₁,_⟩:=Tail95.limits h
    have hh:a*9≤a*j:=Nat.mul_le_mul_left a hj₀
    have hmin:=Nat.mul_le_mul_left a (min_le_left b 20)
    have hmax:=Nat.mul_le_mul_left a (min_le_right b 20)
    have billG:=D.mixed95 hf ht hp h gn (hf.isRelPrime_iff_not_dvd.mpr hg)
      (B:=32160-a*min b 20) (J:=13920-a*j) (by omega) (by omega) (by omega)
    rw [Tail95.bill_diff (show a*b≤32160 by omega) (show a*j≤13920 by omega)] at billG
    have hdf:=Part41.proper_partial hf.ne_zero 3 ht hp
    have dn:pderiv 3 f ≠ 0:=fun he=>hdf (he.symm ▸ dvd_zero _)
    have db:=db95 f
    have large:j=13 ∨ 13≤b:=by unfold b j; unfold Tail95.Hot at h;omega
    have billD:=D.mixed95 hf ht hp h dn (hf.isRelPrime_iff_not_dvd.mpr hdf)
      (B:=max b j) (J:=max j 11) (by omega) (db.1.trans (le_max_left _ _)) (db.2.1.trans (le_max_left _ _))
    apply hbad.not_ge
    apply Nat.le_of_mul_le_mul_left _ (show 0<k-3-a by omega)
    exact (accounting95 D branches hf.ne_zero dn gn hw).trans
      ((Nat.add_le_add billG (Nat.mul_le_mul_left _ billD)).trans limit)
  by_cases e:b=22 ∧ j=11
  · obtain ⟨hb,hj⟩:=e
    have ht':(shape4 f).t≤3:=by
      have hh:=(Proof07.index_range f).2
      unfold j at hj
      omega
    rw [hb,hj] at hd
    refine Proof08.block108b (source w) ⟨_,source_mass108 w⟩ hf.ne_zero (fits95 w) hb hj ht ht' hd ?_
    intro k a hka g hw hgb hgj
    by_contra hg
    have gn:g≠0:=fun he=>hg (he.symm ▸ dvd_zero _)
    have billG:=D.mixed95 hf ht hp h gn (hf.isRelPrime_iff_not_dvd.mpr hg)
      (B:=20000) (J:=9500) (by decide) hgb hgj
    have hdf:=Part41.proper_partial hf.ne_zero 3 ht hp
    have dn:pderiv 3 f ≠ 0:=fun he=>hdf (he.symm ▸ dvd_zero _)
    have db:=db95 f
    have large:j=13 ∨ 13≤b:=by unfold b j; unfold Tail95.Hot at h;omega
    have billD:=D.mixed95 hf ht hp h dn (hf.isRelPrime_iff_not_dvd.mpr hdf)
      (B:=max b j) (J:=max j 11) (by omega) (db.1.trans (le_max_left _ _)) (db.2.1.trans (le_max_left _ _))
    have limit : Tail95.bill b j 20000 9500 + (k-3-a) * Tail95.order b j ≤
        (k-3-a)*Tail95.fee b j:=by
      rw [hka,hb,hj]
      decide +kernel
    apply hbad.not_ge
    apply Nat.le_of_mul_le_mul_left _ (show 0<k-3-a by omega)
    exact (accounting95 D branches hf.ne_zero dn gn hw).trans
      ((Nat.add_le_add billG (Nat.mul_le_mul_left _ billD)).trans limit)
  exact Proof08.block95 (source w) hf.ne_zero (fits95 w) (le_refl b) (le_refl j) ht
    (Tail95.force b j) hd 1560 (fun k hk=>Or.inr (Tail95.obsolete h hk)) (Tail95.impossible h e)

end
end Koala6979.Solve12
