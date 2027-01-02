-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart030
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Valuation.Basic
set_option linter.all false
set_option Elab.async false
namespace bd8.gfi
set_option autoImplicit false
open Polynomial MvPolynomial
open scoped BigOperators Classical Polynomial
noncomputable section
section Lagrange
variable {L:Type*} [Field L]
def ggf {n:ℕ} (d0b:Fin n→ L) (S:Finset (Fin n)):(Polynomial L):=
 ∏i∈S,(Polynomial.X-Polynomial.C (d0b i))
def k1q {n:ℕ} (d0b:Fin n→ L):(Polynomial L):=
 ggf d0b Finset.univ
lemma k1l {n:ℕ} (d0b:Fin n→ L) (S:Finset (Fin n)):
  (ggf d0b S).Monic:=
 Polynomial.monic_prod_of_monic S _ fun i _=>Polynomial.monic_X_sub_C (d0b i)
lemma k1n {n:ℕ} (d0b:Fin n→ L) (S:Finset (Fin n)):
  ggf d0b S≠0:=
 (k1l d0b S).ne_zero
lemma k1m {n:ℕ} (d0b:Fin n→ L) (S:Finset (Fin n)):
  (ggf d0b S).natDegree=S.card:=by
 unfold ggf
 rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>Polynomial.monic_X_sub_C (d0b i))]
 simp
lemma k1s {n:ℕ} (d0b:Fin n→ L):(k1q d0b).Monic:=
 k1l d0b Finset.univ
lemma k1u {n:ℕ} (d0b:Fin n→ L):k1q d0b≠0:=
 (k1s d0b).ne_zero
lemma k1t {n:ℕ} (d0b:Fin n→ L):(k1q d0b).natDegree=n:=by
 rw[k1q,k1m,Finset.card_univ,Fintype.card_fin]
lemma k1r {n:ℕ} (d0b:Fin n→ L) (i:Fin n):
  (k1q d0b).eval (d0b i)=0:=by
 unfold k1q ggf
 rw[Polynomial.eval_prod]
 refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
 simp
lemma k1k {n:ℕ} {d0b:Fin n→ L}
  (h_inj:Function.Injective d0b) {S:Finset (Fin n)} {p:(Polynomial L)}
  (hroot:∀i∈S,p.eval (d0b i)=0):
  ggf d0b S∣p:=by
 induction S using Finset.induction_on generalizing p with
 | empty=>
  unfold ggf;rw[Finset.prod_empty];exact one_dvd p
 | @insert a S ha ih=>
  have hdvdS:ggf d0b S∣p:=
   ih fun i hi=>hroot i (Finset.mem_insert_of_mem hi)
  obtain⟨q,rfl⟩:=hdvdS
  have heval:(ggf d0b S).eval (d0b a)*q.eval (d0b a)=0:=by
   rw[←Polynomial.eval_mul];exact hroot a (Finset.mem_insert_self a S)
  have hprod_ne:(ggf d0b S).eval (d0b a)≠0:=by
   unfold ggf
   rw[Polynomial.eval_prod,Finset.prod_ne_zero_iff]
   intro j hj
   rw[Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
   exact sub_ne_zero.mpr fun hEq=>ha (h_inj hEq ▸ hj)
  have hq_root:q.IsRoot (d0b a):=(mul_eq_zero.mp heval).resolve_left hprod_ne
  obtain⟨q',rfl⟩:=Polynomial.dvd_iff_isRoot.mpr hq_root
  refine⟨q', ?_⟩
  unfold ggf
  rw[Finset.prod_insert ha];ring
theorem k09 {n:ℕ} {d0b:Fin n→ L}
  (h_inj:Function.Injective d0b) (wordL:Fin n→ L):
  ∃W:(Polynomial L), ∀i:Fin n,W.eval (d0b i)=wordL i:=by
 let denom:Fin n→ L:=fun i=> ∏j∈Finset.univ.erase i,(d0b i-d0b j)
 have hdenom_ne:∀i:Fin n,denom i≠0:=fun i=>by
  dsimp only[denom]
  rw[Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr fun hEq=>(Finset.mem_erase.mp hj).1 (h_inj hEq.symm)
 let W:(Polynomial L):= ∑i:Fin n,
  Polynomial.C (wordL i*(denom i)⁻¹) *
   ∏j∈Finset.univ.erase i,(Polynomial.X-Polynomial.C (d0b j))
 refine⟨W,fun i₀=> ?_⟩
 dsimp only[W]
 rw[←Polynomial.coe_evalRingHom,map_sum,Finset.sum_eq_single i₀]
 · simp only[Polynomial.coe_evalRingHom]
   rw[Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod]
   have hprod:(∏j∈Finset.univ.erase i₀,(Polynomial.X-Polynomial.C (d0b j)).eval (d0b i₀)) =
     denom i₀:=by
    dsimp only[denom]
    refine Finset.prod_congr rfl fun j _=>by simp
   rw[hprod,mul_assoc,inv_mul_cancel₀ (hdenom_ne i₀),mul_one]
 · intro i _ hne
   simp only[Polynomial.coe_evalRingHom]
   rw[Polynomial.eval_mul,Polynomial.eval_prod,
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ i₀⟩) (by simp),
    mul_zero]
 · intro h;exact absurd (Finset.mem_univ i₀) h
end Lagrange
section PopovReduction
variable {L:Type*} [Field L]
def gf8 (k:ℕ) (r:(Polynomial L)×(Polynomial L)):ℕ:=
 max (if r.1=0 then 0 else k+r.1.natDegree) r.2.natDegree
def k1c (k:ℕ) (r:(Polynomial L)×(Polynomial L)):L:=
 if k≤gf8 k r then r.1.coeff (gf8 k r-k) else 0
def k1d (k:ℕ) (r:(Polynomial L)×(Polynomial L)):L:=
 r.2.coeff (gf8 k r)
private lemma k0X (k:ℕ) (p:(Polynomial L)) (j:ℕ):
  (Polynomial.X^k*p).coeff j=if k≤j then p.coeff (j-k) else 0:=by
 rw[mul_comm,Polynomial.coeff_mul_X_pow']
private lemma k0Z (k:ℕ) (r:(Polynomial L)×(Polynomial L)):
  (Polynomial.X^k*r.1).coeff (gf8 k r)=k1c k r:=by
 rw[k0X];rfl
private lemma k03 (k:ℕ) (r:(Polynomial L)×(Polynomial L)):
  r.2.coeff (gf8 k r)=k1d k r:=rfl
private lemma k0Y (k:ℕ) (r:(Polynomial L)×(Polynomial L)) {j:ℕ}
  (hj:gf8 k r<j):(Polynomial.X^k*r.1).coeff j=0:=by
 rw[k0X]
 split_ifs with hkj
 · by_cases hr1:r.1=0
   · rw[hr1,Polynomial.coeff_zero]
   · apply Polynomial.coeff_eq_zero_of_natDegree_lt
     have hle:k+r.1.natDegree≤gf8 k r:=by
      unfold gf8;rw[ite_eq_right hr1];exact le_max_left _ _
     omega
 · rfl
private lemma k02 (k:ℕ) (r:(Polynomial L)×(Polynomial L)) {j:ℕ}
  (hj:gf8 k r<j):r.2.coeff j=0:=by
 apply Polynomial.coeff_eq_zero_of_natDegree_lt
 have hle:r.2.natDegree≤gf8 k r:=le_max_right _ _
 omega
private lemma k1e (k:ℕ) {r:(Polynomial L)×(Polynomial L)} (hr:r≠(0,0)):
  k1c k r≠0∨k1d k r≠0:=by
 by_cases hr1:r.1=0
 · have hr2:r.2≠0:=fun h2=>hr (Prod.ext hr1 h2)
   right
   unfold k1d gf8
   rw[ite_eq_left hr1,max_eq_right (Nat.zero_le _)]
   exact Polynomial.leadingCoeff_ne_zero.mpr hr2
 · have hwt_eq:gf8 k r=max (k+r.1.natDegree) r.2.natDegree:=by
    unfold gf8;rw[ite_eq_right hr1]
   by_cases hcmp:r.2.natDegree≤k+r.1.natDegree
   · left
     have hwt:gf8 k r=k+r.1.natDegree:=by rw[hwt_eq,max_eq_left hcmp]
     unfold k1c
     rw[hwt,ite_eq_left (Nat.le_add_right k _),Nat.add_sub_cancel_left]
     exact Polynomial.leadingCoeff_ne_zero.mpr hr1
   · push Not at hcmp
     right
     have hwt:gf8 k r=r.2.natDegree:=by rw[hwt_eq,max_eq_right (le_of_lt hcmp)]
     have hr2:r.2≠0:=fun h2=>by rw[h2,Polynomial.natDegree_zero] at hcmp;omega
     unfold k1d
     rw[hwt]
     exact Polynomial.leadingCoeff_ne_zero.mpr hr2
private lemma k01 {p q:(Polynomial L)} {wp wq N:ℕ}
  (hp:∀j,wp<j→p.coeff j=0) (hq:∀j,wq<j→ q.coeff j=0)
  (hN:wp+wq<N):(p*q).coeff N=0:=by
 rw[Polynomial.coeff_mul]
 refine Finset.sum_eq_zero fun x hx=> ?_
 have hsum:x.1+x.2=N:=Finset.mem_antidiagonal.mp hx
 by_cases h1:wp<x.1
 · rw[hp x.1 h1,zero_mul]
 · have h2:wq<x.2:=by omega
   rw[hq x.2 h2,mul_zero]
private lemma k00 {p q:(Polynomial L)} {wp wq:ℕ}
  (hp:∀j,wp<j→p.coeff j=0) (hq:∀j,wq<j→ q.coeff j=0):
  (p*q).coeff (wp+wq)=p.coeff wp*q.coeff wq:=by
 rw[Polynomial.coeff_mul,Finset.sum_eq_single (wp,wq)]
 · intro x hx hne
   have hsum:x.1+x.2=wp+wq:=Finset.mem_antidiagonal.mp hx
   by_cases h1:wp<x.1
   · rw[hp x.1 h1,zero_mul]
   · have h2:wq<x.2:=by
      by_contra hle
      apply hne
      exact Prod.ext (by omega) (by omega)
     rw[hq x.2 h2,mul_zero]
 · intro hnot;exact absurd (Finset.mem_antidiagonal (a:=(wp,wq)).mpr rfl) hnot
private lemma k0V (k:ℕ) (a b:(Polynomial L)×(Polynomial L)) {j:ℕ}
  (hj:gf8 k a+gf8 k b<j):
  (Polynomial.X^k*(a.1*b.2-a.2*b.1)).coeff j=0:=by
 have heq:Polynomial.X^k*(a.1*b.2-a.2*b.1) =
   (Polynomial.X^k*a.1)*b.2-a.2*(Polynomial.X^k*b.1):=by ring
 rw[heq,Polynomial.coeff_sub,
  k01 (fun _ h=>k0Y k a h)
   (fun _ h=>k02 k b h) hj,
  k01 (fun _ h=>k02 k a h)
   (fun _ h=>k0Y k b h) hj,
  sub_self]
private lemma k0W (k:ℕ) (a b:(Polynomial L)×(Polynomial L)):
  (Polynomial.X^k*(a.1*b.2-a.2*b.1)).coeff (gf8 k a+gf8 k b) =
   k1c k a*k1d k b-k1d k a*k1c k b:=by
 have heq:Polynomial.X^k*(a.1*b.2-a.2*b.1) =
   (Polynomial.X^k*a.1)*b.2-a.2*(Polynomial.X^k*b.1):=by ring
 rw[heq,Polynomial.coeff_sub,
  k00 (fun _ h=>k0Y k a h)
   (fun _ h=>k02 k b h),
  k00 (fun _ h=>k02 k a h)
   (fun _ h=>k0Y k b h),
  k0Z,k03,k03,k0Z]
structure gfe {n:ℕ} (k:ℕ) (d0b wordL:Fin n→ L) where
 W:(Polynomial L)
 a:(Polynomial L)×(Polynomial L)
 b:(Polynomial L)×(Polynomial L)
 k04:L
 k0N:∀i:Fin n,W.eval (d0b i)=wordL i
 k06:k1q d0b∣(a.1*W+a.2)
 k07:k1q d0b∣(b.1*W+b.2)
 k05:k04≠0
 det_eq:a.1*b.2-a.2*b.1=Polynomial.C k04*k1q d0b
 k1v:gf8 k a≤gf8 k b
 k1w:gf8 k a+gf8 k b=n+k
lemma gfe.det_ne_zero {n k:ℕ} {d0b wordL:Fin n→ L}
  (B:gfe k d0b wordL):B.a.1*B.b.2-B.a.2*B.b.1≠0:=by
 rw[B.det_eq]
 exact mul_ne_zero (Polynomial.C_ne_zero.mpr B.k05) (k1u d0b)
theorem k1a {n:ℕ} (k:ℕ) {d0b:Fin n→ L}
  (h_inj:Function.Injective d0b) (wordL:Fin n→ L):
  Nonempty (gfe k d0b wordL):=by
 obtain⟨W,hW_eval⟩:=k09 h_inj wordL
 let J:=k1q d0b
 have hJ_monic:J.Monic:=k1s d0b
 have hJ_ne0:J≠0:=hJ_monic.ne_zero
 have hJ_deg:J.natDegree=n:=k1t d0b
 have hred:∀(M:ℕ) (a b:(Polynomial L)×(Polynomial L)) (c:L),
   gf8 k a+gf8 k b≤M →
   J∣(a.1*W+a.2) →
   J∣(b.1*W+b.2) →
   c≠0 →
   a.1*b.2-a.2*b.1=Polynomial.C c*J →
   Nonempty (gfe k d0b wordL):=by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih=>
   intro a b c hM hdvd_a hdvd_b hc amJ
   suffices hordered:∀(a' b':(Polynomial L)×(Polynomial L)) (c':L),
     gf8 k a'+gf8 k b'≤M →
     gf8 k a'≤gf8 k b' →
     J∣(a'.1*W+a'.2) →
     J∣(b'.1*W+b'.2) →
     c'≠0 →
     a'.1*b'.2-a'.2*b'.1=Polynomial.C c'*J →
     Nonempty (gfe k d0b wordL) by
    by_cases hle:gf8 k a≤gf8 k b
    · exact hordered a b c hM hle hdvd_a hdvd_b hc amJ
    · refine hordered b a (-c) (by omega) (by omega) hdvd_b hdvd_a (neg_ne_zero.mpr hc) ?_
      rw[map_neg,neg_mul, ←amJ];ring
   intro a b c hM hle hdvd_a hdvd_b hc amJ
   have hdet_ne0:a.1*b.2-a.2*b.1≠0:=by
    rw[amJ];exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hJ_ne0
   have ha_ne0:a≠(0,0):=fun h0=>by
    rw[h0] at hdet_ne0;simp at hdet_ne0
   by_cases hld:k1c k a*k1d k b-k1d k a*k1c k b≠0
   ·
    have hXdet_deg:(Polynomial.X^k*(a.1*b.2-a.2*b.1)).natDegree =
      gf8 k a+gf8 k b:=by
     apply le_antisymm
     · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj=>
        k0V k a b hj
     · apply Polynomial.le_natDegree_of_ne_zero
       rw[k0W];exact hld
    have hXdet_deg2:(Polynomial.X^k*(a.1*b.2-a.2*b.1)).natDegree=n+k:=by
     rw[amJ,Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero)
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hJ_ne0),
      Polynomial.natDegree_X_pow,Polynomial.natDegree_C_mul hc,hJ_deg]
     omega
    exact⟨{
     W:=W
     a:=a
     b:=b
     k04:=c
     k0N:=hW_eval
     k06:=hdvd_a
     k07:=hdvd_b
     k05:=hc
     det_eq:=amJ
     k1v:=hle
     k1w:=by omega
    }⟩
   ·
    push Not at hld
    have hscale:∃α:L,k1c k b=α*k1c k a∧k1d k b=α*k1d k a:=by
     rcases k1e k ha_ne0 with h0 | h1
     · refine⟨k1c k b/k1c k a,by field_simp [h0], ?_⟩
       have heq:k1c k a*k1d k b=k1d k a*k1c k b:=sub_eq_zero.mp hld
       rw[div_mul_eq_mul_div,eq_div_iff h0]
       calc k1d k b*k1c k a=k1c k a*k1d k b:=mul_comm _ _
        _=k1d k a*k1c k b:=heq
        _=k1c k b*k1d k a:=mul_comm _ _
     · refine⟨k1d k b/k1d k a, ?_,by field_simp [h1]⟩
       have heq:k1c k a*k1d k b=k1d k a*k1c k b:=sub_eq_zero.mp hld
       rw[div_mul_eq_mul_div,eq_div_iff h1]
       calc k1c k b*k1d k a=k1d k a*k1c k b:=mul_comm _ _
        _=k1c k a*k1d k b:=heq.symm
        _=k1d k b*k1c k a:=mul_comm _ _
    obtain⟨α,hα0,hα1⟩:=hscale
    let s:ℕ:=gf8 k b-gf8 k a
    let fac:(Polynomial L):=Polynomial.C α*Polynomial.X^s
    let b':(Polynomial L)×(Polynomial L):=(b.1-fac*a.1,b.2-fac*a.2)
    have hdet':a.1*b'.2-a.2*b'.1=Polynomial.C c*J:=by
     dsimp only[b'];rw[←amJ];ring
    have hdvd_b':J∣(b'.1*W+b'.2):=by
     dsimp only[b']
     have heq:(b.1-fac*a.1)*W+(b.2-fac*a.2) =
       (b.1*W+b.2)-fac*(a.1*W+a.2):=by ring
     rw[heq];exact dvd_sub hdvd_b (dvd_mul_of_dvd_right hdvd_a fac)
    have hb'_ne0:b'≠(0,0):=fun h0=>by
     rw[h0] at hdet'
     have hzero:(0:(Polynomial L))=Polynomial.C c*J:=by simpa using hdet'
     exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hJ_ne0 hzero.symm
    have hshift_coeff:∀(p:(Polynomial L)) (j:ℕ),
      (fac*p).coeff j=if s≤j then α*p.coeff (j-s) else 0:=fun p j=>by
     dsimp only[fac]
     rw[mul_assoc,Polynomial.coeff_C_mul,mul_comm (Polynomial.X^s),Polynomial.coeff_mul_X_pow']
     split_ifs<;>simp
    have hb'1_ge:∀j,gf8 k b≤j→(Polynomial.X^k*b'.1).coeff j=0:=fun j hj=>by
     dsimp only[b']
     have heq:Polynomial.X^k*(b.1-fac*a.1) =
       Polynomial.X^k*b.1-fac*(Polynomial.X^k*a.1):=by ring
     rw[heq,Polynomial.coeff_sub,hshift_coeff (Polynomial.X^k*a.1) j,
      ite_eq_left (by dsimp only[s];omega)]
     by_cases heqj:j=gf8 k b
     · subst heqj
       have hsub:gf8 k b-s=gf8 k a:=by dsimp only[s];omega
       rw[hsub,k0Z,k0Z,hα0,sub_self]
     · have hgt_b:gf8 k b<j:=by omega
       have hgt_a:gf8 k a<j-s:=by dsimp only[s];omega
       rw[k0Y k b hgt_b,k0Y k a hgt_a,
        mul_zero,sub_self]
    have hb'2_ge:∀j,gf8 k b≤j→ b'.2.coeff j=0:=fun j hj=>by
     dsimp only[b']
     rw[Polynomial.coeff_sub,hshift_coeff a.2 j,ite_eq_left (by dsimp only[s];omega)]
     by_cases heqj:j=gf8 k b
     · subst heqj
       have hsub:gf8 k b-s=gf8 k a:=by dsimp only[s];omega
       rw[hsub,k03,k03,hα1,sub_self]
     · have hgt_b:gf8 k b<j:=by omega
       have hgt_a:gf8 k a<j-s:=by dsimp only[s];omega
       rw[k02 k b hgt_b,k02 k a hgt_a,
        mul_zero,sub_self]
    have hwt_b_pos:0<gf8 k b:=by
     by_contra h0
     have hwt0:gf8 k b=0:=by omega
     have h1:Polynomial.X^k*b'.1=0:=by
      ext j;exact hb'1_ge j (by omega)
     have hb1:b'.1=0:=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero k Polynomial.X_ne_zero)
     have hb2:b'.2=0:=by
      ext j;exact hb'2_ge j (by omega)
     exact hb'_ne0 (Prod.ext hb1 hb2)
    have hwt_b'_lt:gf8 k b'<gf8 k b:=by
     change max (if b'.1=0 then 0 else k+b'.1.natDegree) b'.2.natDegree<gf8 k b
     refine max_lt ?_ ?_
     · split_ifs with h1
       · exact hwt_b_pos
       · have hne:Polynomial.X^k*b'.1≠0:=
          mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) h1
         have hdeg:(Polynomial.X^k*b'.1).natDegree=k+b'.1.natDegree:=by
          rw[Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) h1,
           Polynomial.natDegree_X_pow]
         rw[←hdeg]
         by_contra hge;push Not at hge
         exact Polynomial.leadingCoeff_ne_zero.mpr hne (hb'1_ge _ hge)
     · by_cases h2:b'.2=0
       · rw[h2,Polynomial.natDegree_zero];exact hwt_b_pos
       · by_contra hge;push Not at hge
         exact Polynomial.leadingCoeff_ne_zero.mpr h2 (hb'2_ge _ hge)
    exact ih (gf8 k a+gf8 k b') (by omega) a b' c le_rfl hdvd_a hdvd_b' hc hdet'
 exact hred (gf8 k (1, -W)+gf8 k (0,J)) (1, -W) (0,J) 1 le_rfl
  (by simp) (by simp) one_ne_zero (by simp)
end PopovReduction
section Dichotomy
variable {L:Type*} [Field L]
lemma k1b {R:Type*} [CommSemiring R] (f:(Polynomial R)):
  (Polynomial.hasseDeriv 2 f).natDegree≤f.natDegree-2:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[Polynomial.hasseDeriv_coeff]
 have hgt:f.natDegree<n+2:=by omega
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt hgt,mul_zero]
lemma k08 {k:ℕ} (r:(Polynomial L)×(Polynomial L)) {f:(Polynomial L)} (hf:f.natDegree≤k):
  (r.1*f+r.2).natDegree≤gf8 k r:=by
 refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (le_max_right _ _))
 by_cases hr1:r.1=0
 · rw[hr1,zero_mul,Polynomial.natDegree_zero];exact Nat.zero_le _
 · calc (r.1*f).natDegree≤r.1.natDegree+f.natDegree:=Polynomial.natDegree_mul_le
    _≤k+r.1.natDegree:=by omega
    _≤gf8 k r:=by unfold gf8;rw[ite_eq_right hr1];exact le_max_left _ _
lemma k1j {n:ℕ} {d0b wordL:Fin n→ L}
  (h_inj:Function.Injective d0b) {W:(Polynomial L)} (hW:∀i:Fin n,W.eval (d0b i)=wordL i)
  {r:(Polynomial L)×(Polynomial L)} (hdvd:k1q d0b∣(r.1*W+r.2))
  {S:Finset (Fin n)} {f:(Polynomial L)} (hmatch:∀i∈S,f.eval (d0b i)=wordL i):
  ggf d0b S∣(r.1*f+r.2):=by
 refine k1k h_inj fun i hi=> ?_
 obtain⟨q,hq⟩:=hdvd
 have hJ0:(r.1*W+r.2).eval (d0b i)=0:=by
  rw[hq,Polynomial.eval_mul,k1r,zero_mul]
 rw[Polynomial.eval_add,Polynomial.eval_mul,hW i] at hJ0
 rw[Polynomial.eval_add,Polynomial.eval_mul,hmatch i hi]
 exact hJ0
lemma gfe.k0P {n k T:ℕ} {d0b wordL:Fin n→ L}
  (B:gfe k d0b wordL) (hTn:T≤n) (hlt:gf8 k B.a<T):
  B.a.1≠0:=by
 intro ha0
 have ha2_ne0:B.a.2≠0:=fun h2=>by
  have h:=B.det_ne_zero
  rw[ha0,h2] at h;simp at h
 have hdvd:k1q d0b∣B.a.2:=by
  have h:=B.k06
  rwa[ha0,zero_mul,zero_add] at h
 have hdeg_J:(k1q d0b).natDegree=n:=k1t d0b
 have hdeg_le:(k1q d0b).natDegree≤B.a.2.natDegree:=
  Polynomial.natDegree_le_of_dvd hdvd ha2_ne0
 have hwt:B.a.2.natDegree≤gf8 k B.a:=le_max_right _ _
 omega
lemma gfe.k0Q {n k T:ℕ} {d0b wordL:Fin n→ L}
  (h_inj:Function.Injective d0b) (B:gfe k d0b wordL)
  (hlt:gf8 k B.a<T)
  {S:Finset (Fin n)} (hS:T≤S.card) {f:(Polynomial L)} (hf:f.natDegree≤k)
  (hmatch:∀i∈S,f.eval (d0b i)=wordL i):
  B.a.1*f+B.a.2=0:=by
 have hdvd:ggf d0b S∣(B.a.1*f+B.a.2):=
  k1j h_inj B.k0N B.k06 hmatch
 by_contra hne0
 have hdeg_le:S.card≤(B.a.1*f+B.a.2).natDegree:=by
  rw[←k1m d0b S]
  exact Polynomial.natDegree_le_of_dvd hdvd hne0
 have hdeg_ub:=k08 B.a hf
 omega
theorem gfe.k0R {n k T:ℕ} {d0b wordL:Fin n→ L}
  (h_inj:Function.Injective d0b) (B:gfe k d0b wordL)
  (hTn:T≤n) (hlt:gf8 k B.a<T)
  {S₁ S₂:Finset (Fin n)} (hS₁:T≤S₁.card) (hS₂:T≤S₂.card)
  {f₁ f₂:(Polynomial L)} (hf₁:f₁.natDegree≤k) (hf₂:f₂.natDegree≤k)
  (hm₁:∀i∈S₁,f₁.eval (d0b i)=wordL i)
  (hm₂:∀i∈S₂,f₂.eval (d0b i)=wordL i):
  f₁=f₂:=by
 have h1:=B.k0Q h_inj hlt hS₁ hf₁ hm₁
 have h2:=B.k0Q h_inj hlt hS₂ hf₂ hm₂
 have hmul:B.a.1*(f₁-f₂)=0:=by
  calc B.a.1*(f₁-f₂)=(B.a.1*f₁+B.a.2)-(B.a.1*f₂+B.a.2):=by ring
   _=0:=by rw[h1,h2,sub_self]
 have ha0:B.a.1≠0:=B.k0P hTn hlt
 exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0)
lemma gfe.k0U {n k T:ℕ} {d0b wordL:Fin n→ L}
  (B:gfe k d0b wordL) (hge:T≤gf8 k B.a):
  gf8 k B.a≤n+k-T∧gf8 k B.b≤n+k-T:=by
 have hle:=B.k1v
 have hsum:=B.k1w
 omega
lemma gfe.k0S {n k T:ℕ} {d0b wordL:Fin n→ L}
  (h_inj:Function.Injective d0b) (B:gfe k d0b wordL)
  (hge:T≤gf8 k B.a)
  {S:Finset (Fin n)} (hS:T≤S.card) {f:(Polynomial L)} (hf:f.natDegree≤k)
  (hmatch:∀i∈S,f.eval (d0b i)=wordL i):
  (∃qU:(Polynomial L),B.a.1*f+B.a.2=ggf d0b S*qU∧qU.natDegree≤n+k-2*T) ∧
  (∃qV:(Polynomial L),B.b.1*f+B.b.2=ggf d0b S*qV∧qV.natDegree≤n+k-2*T):=by
 obtain⟨hwa,hwb⟩:=B.k0U hge
 have hDf_ne0:ggf d0b S≠0:=k1n d0b S
 have hDf_deg:(ggf d0b S).natDegree=S.card:=k1m d0b S
 have hfactor:∀(r:(Polynomial L)×(Polynomial L)),k1q d0b∣(r.1*B.W+r.2) →
   gf8 k r≤n+k-T →
   ∃q:(Polynomial L),r.1*f+r.2=ggf d0b S*q∧q.natDegree≤n+k-2*T:=by
  intro r hdvd hwr
  obtain⟨q,hq⟩:=k1j h_inj B.k0N hdvd hmatch
  refine⟨q,hq, ?_⟩
  by_cases hq0:q=0
  · rw[hq0,Polynomial.natDegree_zero];exact Nat.zero_le _
  · have hmul_deg:(ggf d0b S).natDegree+q.natDegree=(r.1*f+r.2).natDegree:=by
     rw[hq,Polynomial.natDegree_mul hDf_ne0 hq0]
    have hub:=k08 r hf
    omega
 exact⟨hfactor B.a B.k06 hwa,hfactor B.b B.k07 hwb⟩
theorem gfe.k0T {n k T:ℕ} {d0b wordL:Fin n→ L}
  (h_inj:Function.Injective d0b) (B:gfe k d0b wordL)
  (hge:T≤gf8 k B.a)
  {S:Finset (Fin n)} (hS:T≤S.card) {f:(Polynomial L)} (hf:f.natDegree≤k)
  (hmatch:∀i∈S,f.eval (d0b i)=wordL i)
  {d t i r j l:ℕ} (hi:i≤d-t) (hrjl:r+j+l≤t):
  ∃q:(Polynomial L),
   (B.a.1*f+B.a.2)^i*(B.b.1*f+B.b.2)^(d-t-i) *
    f^r*(f.derivative)^j*(Polynomial.hasseDeriv 2 f)^l =
    (ggf d0b S)^(d-t)*q ∧
   q.natDegree≤(n+k-2*T)*(d-t)+k*t:=by
 obtain⟨⟨qU,hqU_eq,hqU_deg⟩,⟨qV,hqV_eq,hqV_deg⟩⟩:=
  B.k0S h_inj hge hS hf hmatch
 let D_f:=ggf d0b S
 let q:(Polynomial L):=qU^i*qV^(d-t-i)*f^r*(f.derivative)^j*(Polynomial.hasseDeriv 2 f)^l
 refine⟨q, ?_, ?_⟩
 · dsimp only[q,D_f]
   rw[hqU_eq,hqV_eq,mul_pow,mul_pow]
   have hexp:i+(d-t-i)=d-t:=Nat.add_sub_of_le hi
   calc (ggf d0b S^i*qU^i) *
      (ggf d0b S^(d-t-i)*qV^(d-t-i)) *
      f^r*f.derivative^j*(Polynomial.hasseDeriv 2 f)^l
     = (ggf d0b S^i*ggf d0b S^(d-t-i)) *
      (qU^i*qV^(d-t-i)*f^r*f.derivative^j*(Polynomial.hasseDeriv 2 f)^l):=by ring
    _=ggf d0b S^(d-t) *
      (qU^i*qV^(d-t-i)*f^r*f.derivative^j*(Polynomial.hasseDeriv 2 f)^l):=by
       rw[←pow_add,hexp]
 · have hder_deg:f.derivative.natDegree≤k:=
    (Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le _ _).trans hf)
   have hh2_deg:(Polynomial.hasseDeriv 2 f).natDegree≤k:=
    (k1b f).trans ((Nat.sub_le _ _).trans hf)
   have hp1:(qU^i).natDegree≤ i*(n+k-2*T):=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left i hqU_deg)
   have hp2:(qV^(d-t-i)).natDegree≤(d-t-i)*(n+k-2*T):=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hqV_deg)
   have hp3:(f^r).natDegree≤r*k:=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left r hf)
   have hp4:(f.derivative^j).natDegree≤j*k:=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hder_deg)
   have hp5:((Polynomial.hasseDeriv 2 f)^l).natDegree≤l*k:=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left l hh2_deg)
   have hmul1:q.natDegree≤(qU^i).natDegree+(qV^(d-t-i)).natDegree +
     (f^r).natDegree+(f.derivative^j).natDegree+((Polynomial.hasseDeriv 2 f)^l).natDegree:=by
    dsimp only[q]
    calc (qU^i*qV^(d-t-i)*f^r*f.derivative^j*(Polynomial.hasseDeriv 2 f)^l).natDegree
      ≤ (qU^i*qV^(d-t-i)*f^r*f.derivative^j).natDegree +
        ((Polynomial.hasseDeriv 2 f)^l).natDegree:=Polynomial.natDegree_mul_le
     _≤((qU^i*qV^(d-t-i)*f^r).natDegree+(f.derivative^j).natDegree) +
        ((Polynomial.hasseDeriv 2 f)^l).natDegree:=by
        have:=Polynomial.natDegree_mul_le (p:=qU^i*qV^(d-t-i)*f^r) (q:=f.derivative^j)
        omega
     _≤(((qU^i*qV^(d-t-i)).natDegree+(f^r).natDegree)+(f.derivative^j).natDegree) +
        ((Polynomial.hasseDeriv 2 f)^l).natDegree:=by
        have:=Polynomial.natDegree_mul_le (p:=qU^i*qV^(d-t-i)) (q:=f^r)
        omega
     _≤_:=by
        have:=Polynomial.natDegree_mul_le (p:=qU^i) (q:=qV^(d-t-i))
        omega
   have hexp:i+(d-t-i)=d-t:=Nat.add_sub_of_le hi
   calc q.natDegree
     ≤ i*(n+k-2*T)+(d-t-i)*(n+k-2*T)+r*k+j*k+l*k:=by omega
    _=(i+(d-t-i))*(n+k-2*T)+(r+j+l)*k:=by ring
    _=(d-t)*(n+k-2*T)+(r+j+l)*k:=by rw[hexp]
    _≤(d-t)*(n+k-2*T)+t*k:=Nat.add_le_add_left (Nat.mul_le_mul_right k hrjl) _
    _=(n+k-2*T)*(d-t)+k*t:=by ring
theorem gge {n k T:ℕ} {d0b:Fin n→ L}
  (h_inj:Function.Injective d0b) (wordL:Fin n→ L)
  (hkT:k<T) (hpos:0<n+k-2*T):
  ∃B:gfe k d0b wordL,
   (gf8 k B.a<T ∧
    ∀{S₁ S₂:Finset (Fin n)},T≤S₁.card→T≤S₂.card →
    ∀{f₁ f₂:(Polynomial L)},f₁.natDegree≤k→f₂.natDegree≤k →
    (∀i∈S₁,f₁.eval (d0b i)=wordL i) →
    (∀i∈S₂,f₂.eval (d0b i)=wordL i)→f₁=f₂) ∨
   (T≤gf8 k B.a∧gf8 k B.a≤n+k-T∧gf8 k B.b≤n+k-T ∧
    ∀{S:Finset (Fin n)},T≤S.card →
    ∀{f:(Polynomial L)},f.natDegree≤k →
    (∀i∈S,f.eval (d0b i)=wordL i) →
    ∀{d t i r j l:ℕ},i≤d-t→ r+j+l≤t →
     ∃q:(Polynomial L),
      (B.a.1*f+B.a.2)^i*(B.b.1*f+B.b.2)^(d-t-i) *
       f^r*(f.derivative)^j*(Polynomial.hasseDeriv 2 f)^l =
       (ggf d0b S)^(d-t)*q ∧
      q.natDegree≤(n+k-2*T)*(d-t)+k*t):=by
 obtain⟨B⟩:=k1a k h_inj wordL
 have hTn:T≤n:=by omega
 refine⟨B, ?_⟩
 by_cases hlt:gf8 k B.a<T
 · left
   refine⟨hlt,fun {_ _} hS₁ hS₂ {_ _} hf₁ hf₂ hm₁ hm₂=>
    B.k0R h_inj hTn hlt hS₁ hS₂ hf₁ hf₂ hm₁ hm₂⟩
 · right
   have hge:T≤gf8 k B.a:=by omega
   obtain⟨hwa,hwb⟩:=B.k0U hge
   refine⟨hge,hwa,hwb,fun {_} hS {_} hf hm {_ _ _ _ _ _} hi hrjl=>
    B.k0T h_inj hge hS hf hm hi hrjl⟩
end Dichotomy
section FourCapSubmodule
abbrev dVZ (L:Type*) [Field L]:=FractionRing (Polynomial L)
abbrev bdH (L:Type*) [Field L]:=MvPolynomial (Fin 4) (dVZ L)
def gfj (d t u w a:ℕ):Set (Fin 4 →₀ ℕ):=
 {m | m 0+m 1+m 2≤d∧m 1+m 2≤t∧m 2≤u∧m 1+2*m 2≤w∧m 3≤a}
theorem k1p (d t u w a:ℕ):(gfj d t u w a).Finite:=by
 let box:Finset (Fin 4 →₀ ℕ):=
  ((Finset.range (d+1) ×ˢ Finset.range (t+1) ×ˢ
   Finset.range (u+1) ×ˢ Finset.range (a+1))).image fun x=>
    Finsupp.single (0:Fin 4) x.1+Finsupp.single (1:Fin 4) x.2.1 +
    Finsupp.single (2:Fin 4) x.2.2.1+Finsupp.single (3:Fin 4) x.2.2.2
 refine box.finite_toSet.subset fun m hm=> ?_
 refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m 0,m 1,m 2,m 3), ?_, ?_⟩)
 · simp only[Finset.mem_product,Finset.mem_range]
   exact⟨by have:=hm.1;omega,by have:=hm.2.1;omega,
    by have:=hm.2.2.1;omega,by have:=hm.2.2.2.2;omega⟩
 · ext k;fin_cases k<;>simp
def ggd (d t u w:ℕ):Finset (ℕ×ℕ×ℕ×ℕ):=
 ((Finset.range (d-t+1) ×ˢ Finset.range (t+1) ×ˢ
  Finset.range (t+1) ×ˢ Finset.range (u+1))).filter fun idx=>
   idx.2.1+idx.2.2.1+idx.2.2.2≤t∧idx.2.2.1+2*idx.2.2.2≤w
lemma gfN {d t u w:ℕ} {idx:ℕ×ℕ×ℕ×ℕ}:
  idx∈ggd d t u w↔
   idx.1≤d-t∧idx.2.1+idx.2.2.1+idx.2.2.2≤t ∧
   idx.2.2.1+2*idx.2.2.2≤w∧idx.2.2.2≤u:=by
 unfold ggd
 simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range]
 omega
variable {L:Type*} [Field L]
def k1f (r:(Polynomial L)×(Polynomial L)):bdH L:=
 MvPolynomial.C (algebraMap (Polynomial L) (dVZ L) r.1)*MvPolynomial.X 0 +
 MvPolynomial.C (algebraMap (Polynomial L) (dVZ L) r.2)
def gf9 (a b:(Polynomial L)×(Polynomial L)) (d t:ℕ) (idx:ℕ×ℕ×ℕ×ℕ):bdH L:=
 k1f a^idx.1*k1f b^(d-t-idx.1) *
  (MvPolynomial.X 0)^idx.2.1*(MvPolynomial.X 1)^idx.2.2.1*(MvPolynomial.X 2)^idx.2.2.2
lemma gga (a b:(Polynomial L)×(Polynomial L)) (d t:ℕ) (idx:ℕ×ℕ×ℕ×ℕ)
  (f:(Polynomial L)) (z:dVZ L):
  let ι:=algebraMap (Polynomial L) (dVZ L)
  MvPolynomial.aeval ![ι f,ι f.derivative,ι (Polynomial.hasseDeriv 2 f),z]
   (gf9 a b d t idx) =
   ι ((a.1*f+a.2)^idx.1*(b.1*f+b.2)^(d-t-idx.1) *
    f^idx.2.1*f.derivative^idx.2.2.1*(Polynomial.hasseDeriv 2 f)^idx.2.2.2):=by
 dsimp only[gf9,k1f]
 simp only[map_mul,map_pow,map_add,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
  Algebra.algebraMap_self,RingHom.id_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
private lemma k1h (r:(Polynomial L)×(Polynomial L)):
  ∀m∈(k1f r).support,m 0≤1∧m 1=0∧m 2=0∧m 3=0:=by
 intro m hm
 unfold k1f at hm
 rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
 · rw[MvPolynomial.C_mul_X_eq_monomial] at h1
   have hm_eq:m=Finsupp.single (0:Fin 4) 1:=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
   subst hm_eq;simp
 · have hm_eq:m=0:=by
    rw[show MvPolynomial.C (algebraMap (Polynomial L) (dVZ L) r.2) =
       MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (algebraMap (Polynomial L) (dVZ L) r.2) from
      (congr_fun (MvPolynomial.monomial_zero' (R:=dVZ L) (σ:=Fin 4)) _).symm] at h2
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
   subst hm_eq;simp
private lemma k1g (r:(Polynomial L)×(Polynomial L)) (n:ℕ):
  ∀m∈(k1f r^n).support,m 0≤n∧m 1=0∧m 2=0∧m 3=0:=by
 induction n with
 | zero=>
  intro m hm
  rw[pow_zero,show(1:bdH L)=MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ L) from
   ((congr_fun (MvPolynomial.monomial_zero' (R:=dVZ L) (σ:=Fin 4)) 1).trans
    (map_one MvPolynomial.C)).symm] at hm
  have hm_eq:m=0:=Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq;simp
 | succ n ih=>
  intro m hm
  rw[pow_succ] at hm
  obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  obtain⟨h10,h11,h12,h13⟩:=ih m₁ hm₁
  obtain⟨h20,h21,h22,h23⟩:=k1h r m₂ hm₂
  simp only[Finsupp.add_apply];omega
theorem k1i (a b:(Polynomial L)×(Polynomial L)) {d t u w:ℕ} (htd:t≤d)
  {idx:ℕ×ℕ×ℕ×ℕ} (hidx:idx∈ggd d t u w):
  ∀m∈(gf9 a b d t idx).support,m∈gfj d t u w 0:=by
 obtain⟨hi,hrjl,hjw,hlu⟩:=gfN.mp hidx
 intro m hm
 have hYZE:(MvPolynomial.X (0:Fin 4):bdH L)^idx.2.1 *
   (MvPolynomial.X 1)^idx.2.2.1*(MvPolynomial.X 2)^idx.2.2.2 =
   MvPolynomial.monomial
    (Finsupp.single 0 idx.2.1+Finsupp.single 1 idx.2.2.1+Finsupp.single 2 idx.2.2.2)
    (1:dVZ L):=by
  simp only[MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,mul_one]
 have hrew:gf9 a b d t idx =
   (k1f a^idx.1*k1f b^(d-t-idx.1)) *
    MvPolynomial.monomial
     (Finsupp.single 0 idx.2.1+Finsupp.single 1 idx.2.2.1+Finsupp.single 2 idx.2.2.2)
     (1:dVZ L):=by
  unfold gf9
  rw[←hYZE];ring
 rw[hrew] at hm
 obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
 obtain⟨ma,hma,mb,hmb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm₁)
 obtain⟨ha0,ha1,ha2,ha3⟩:=k1g a idx.1 ma hma
 obtain⟨hb0,hb1,hb2,hb3⟩:=k1g b (d-t-idx.1) mb hmb
 have hm₂_eq:m₂=Finsupp.single (0:Fin 4) idx.2.1+Finsupp.single (1:Fin 4) idx.2.2.1 +
   Finsupp.single (2:Fin 4) idx.2.2.2:=
  Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
 subst hm₂_eq
 refine⟨?_, ?_, ?_, ?_, ?_⟩<;>simp[Finsupp.add_apply]<;>omega
private lemma k0O {a b:(Polynomial L)×(Polynomial L)}
  (amJ:a.1*b.2-a.2*b.1≠0) {M y₁:ℕ} (hy:y₁≤M):
  (MvPolynomial.X (0:Fin 4):bdH L)^y₁ ∈
   Submodule.span (dVZ L)
    ((Finset.range (M+1)).image (fun i=>k1f a^i*k1f b^(M-i)):Set (bdH L)):=by
 let ι:=algebraMap (Polynomial L) (dVZ L)
 let α₀:dVZ L:=ι a.1
 let α₁:dVZ L:=ι a.2
 let β₀:dVZ L:=ι b.1
 let β₁:dVZ L:=ι b.2
 let Δ:dVZ L:=α₀*β₁-α₁*β₀
 have hΔ:Δ≠0:=by
  have hEq:Δ=ι (a.1*b.2-a.2*b.1):=by dsimp only[Δ,α₀,α₁,β₀,β₁];simp
  rw[hEq]
  exact(map_ne_zero_iff ι (IsFractionRing.injective (Polynomial L) (dVZ L))).mpr amJ
 have hY:(MvPolynomial.X (0:Fin 4):bdH L) =
   (β₁/Δ)•k1f a+(-α₁/Δ)•k1f b:=by
  unfold k1f
  simp only[MvPolynomial.smul_eq_C_mul]
  have hc1:(MvPolynomial.C (β₁/Δ)*MvPolynomial.C α₀ +
    MvPolynomial.C (-α₁/Δ)*MvPolynomial.C β₀:bdH L)=1:=by
   rw[←map_mul, ←map_mul, ←map_add]
   have h1:β₁/Δ*α₀ + -α₁/Δ*β₀=1:=by
    rw[div_mul_eq_mul_div,div_mul_eq_mul_div, ←add_div,div_eq_iff hΔ]
    dsimp only[Δ];ring
   rw[h1,map_one]
  have hc0:(MvPolynomial.C (β₁/Δ)*MvPolynomial.C α₁ +
    MvPolynomial.C (-α₁/Δ)*MvPolynomial.C β₁:bdH L)=0:=by
   rw[←map_mul, ←map_mul, ←map_add]
   have h0:β₁/Δ*α₁ + -α₁/Δ*β₁=0:=by
    rw[div_mul_eq_mul_div,div_mul_eq_mul_div, ←add_div,
     show β₁*α₁ + -α₁*β₁=0 by ring,zero_div]
   rw[h0,map_zero]
  calc (MvPolynomial.X (0:Fin 4):bdH L)
    = (1:bdH L)*MvPolynomial.X 0+0:=by ring
   _=(MvPolynomial.C (β₁/Δ)*MvPolynomial.C α₀ +
      MvPolynomial.C (-α₁/Δ)*MvPolynomial.C β₀)*MvPolynomial.X 0 +
     (MvPolynomial.C (β₁/Δ)*MvPolynomial.C α₁ +
      MvPolynomial.C (-α₁/Δ)*MvPolynomial.C β₁):=by rw[hc1,hc0]
   _=_:=by dsimp only[α₀,α₁,β₀,β₁];ring
 have h1:(1:bdH L)=(-β₀/Δ)•k1f a+(α₀/Δ)•k1f b:=by
  unfold k1f
  simp only[MvPolynomial.smul_eq_C_mul]
  have hc1:(MvPolynomial.C (-β₀/Δ)*MvPolynomial.C α₀ +
    MvPolynomial.C (α₀/Δ)*MvPolynomial.C β₀:bdH L)=0:=by
   rw[←map_mul, ←map_mul, ←map_add]
   have h0: -β₀/Δ*α₀+α₀/Δ*β₀=0:=by
    rw[div_mul_eq_mul_div,div_mul_eq_mul_div, ←add_div,
     show -β₀*α₀+α₀*β₀=0 by ring,zero_div]
   rw[h0,map_zero]
  have hc0:(MvPolynomial.C (-β₀/Δ)*MvPolynomial.C α₁ +
    MvPolynomial.C (α₀/Δ)*MvPolynomial.C β₁:bdH L)=1:=by
   rw[←map_mul, ←map_mul, ←map_add]
   have h1': -β₀/Δ*α₁+α₀/Δ*β₁=1:=by
    rw[div_mul_eq_mul_div,div_mul_eq_mul_div, ←add_div,div_eq_iff hΔ]
    dsimp only[Δ];ring
   rw[h1',map_one]
  calc (1:bdH L)
    = (0:bdH L)*MvPolynomial.X 0+1:=by ring
   _=(MvPolynomial.C (-β₀/Δ)*MvPolynomial.C α₀ +
      MvPolynomial.C (α₀/Δ)*MvPolynomial.C β₀)*MvPolynomial.X 0 +
     (MvPolynomial.C (-β₀/Δ)*MvPolynomial.C α₁ +
      MvPolynomial.C (α₀/Δ)*MvPolynomial.C β₁):=by rw[hc1,hc0]
   _=_:=by dsimp only[α₀,α₁,β₀,β₁];ring
 have hprod:(MvPolynomial.X (0:Fin 4):bdH L)^y₁ =
   ((β₁/Δ)•k1f a+(-α₁/Δ)•k1f b)^y₁ *
   ((-β₀/Δ)•k1f a+(α₀/Δ)•k1f b)^(M-y₁):=by
  rw[←hY, ←h1,one_pow,mul_one]
 rw[hprod,add_pow,add_pow,Finset.sum_mul]
 refine Submodule.sum_mem _ fun p hp=> ?_
 rw[Finset.mul_sum]
 refine Submodule.sum_mem _ fun q hq=> ?_
 have hp_le:p≤y₁:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
 have hq_le:q≤M-y₁:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
 have hpq_le:p+q≤M:=by omega
 have hrem:(y₁-p)+(M-y₁-q)=M-(p+q):=by omega
 let coeff:dVZ L:=
  (β₁/Δ)^p*(-α₁/Δ)^(y₁-p)*(Nat.choose y₁ p:dVZ L) *
  ((-β₀/Δ)^q*(α₀/Δ)^(M-y₁-q)*(Nat.choose (M-y₁) q:dVZ L))
 have hterm:((β₁/Δ)•k1f a)^p*((-α₁/Δ)•k1f b)^(y₁-p) *
    (Nat.choose y₁ p:bdH L) *
   (((-β₀/Δ)•k1f a)^q*((α₀/Δ)•k1f b)^(M-y₁-q) *
    (Nat.choose (M-y₁) q:bdH L)) =
   coeff•(k1f a^(p+q)*k1f b^(M-(p+q))):=by
  dsimp only[coeff]
  rw[show(Nat.choose y₁ p:bdH L)=MvPolynomial.C (Nat.choose y₁ p:dVZ L) from
     (map_natCast (MvPolynomial.C:dVZ L →+* bdH L) _).symm,
   show(Nat.choose (M-y₁) q:bdH L)=MvPolynomial.C (Nat.choose (M-y₁) q:dVZ L) from
     (map_natCast (MvPolynomial.C:dVZ L →+* bdH L) _).symm]
  simp only[MvPolynomial.smul_eq_C_mul,map_mul,map_pow]
  rw[←hrem,pow_add,pow_add]
  ring
 rw[hterm]
 refine Submodule.smul_mem _ coeff (Submodule.subset_span ?_)
 exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p+q,Finset.mem_range.mpr (by omega),rfl⟩)
theorem ggb {a b:(Polynomial L)×(Polynomial L)}
  (amJ:a.1*b.2-a.2*b.1≠0) {d t u w:ℕ} (htd:t≤d):
  Submodule.span (dVZ L)
   (((ggd d t u w).image (gf9 a b d t):Finset (bdH L)):Set (bdH L)) =
  Submodule.span (dVZ L)
   ((fun m=>MvPolynomial.monomial m (1:dVZ L)) '' gfj d t u w 0):=by
 apply le_antisymm
 · rw[Submodule.span_le]
   rintro p hp
   obtain⟨idx,hidx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hp)
   rw[MvPolynomial.as_sum (p:=gf9 a b d t idx)]
   refine Submodule.sum_mem _ fun m hm=> ?_
   have hmem:m∈gfj d t u w 0:=k1i a b htd hidx m hm
   have hsmul:MvPolynomial.monomial m ((gf9 a b d t idx).coeff m) =
     ((gf9 a b d t idx).coeff m)•MvPolynomial.monomial m (1:dVZ L):=by
    rw[MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
   rw[hsmul]
   exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,hmem,rfl⟩)
 · rw[Submodule.span_le]
   rintro _ ⟨m,hm,rfl⟩
   have hm012:m 0+m 1+m 2≤d:=hm.1
   have hm12:m 1+m 2≤t:=hm.2.1
   have hm2:m 2≤u:=hm.2.2.1
   have hm12w:m 1+2*m 2≤w:=hm.2.2.2.1
   have hm3:m 3=0:=Nat.eq_zero_of_le_zero hm.2.2.2.2
   let y₁:ℕ:=min (m 0) (d-t)
   let r:ℕ:=m 0-y₁
   have hy₁_le:y₁≤d-t:=min_le_right _ _
   have hy₁_add_r:y₁+r=m 0:=Nat.add_sub_of_le (min_le_left _ _)
   have hrjl:r+m 1+m 2≤t:=by
    dsimp only[r,y₁]
    by_cases hcmp:m 0≤d-t
    · rw[min_eq_left hcmp];omega
    · rw[min_eq_right (le_of_not_ge hcmp)];omega
   let tail:bdH L:=
    (MvPolynomial.X 0)^r*(MvPolynomial.X 1)^(m 1)*(MvPolynomial.X 2)^(m 2)
   have hmon_eq:MvPolynomial.monomial m (1:dVZ L) =
     (MvPolynomial.X (0:Fin 4):bdH L)^y₁*tail:=by
    have hm_decomp:m=Finsupp.single (0:Fin 4) (m 0)+Finsupp.single (1:Fin 4) (m 1) +
      Finsupp.single (2:Fin 4) (m 2):=by
     ext k;fin_cases k<;>simp[hm3]
    dsimp only[tail]
    conv_lhs=>rw[hm_decomp, ←hy₁_add_r]
    simp only[MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,mul_one,
     Finsupp.single_add,add_assoc]
   dsimp only
   rw[hmon_eq]
   have hmem_y₁:=k0O amJ hy₁_le
   refine Submodule.span_induction
    (p:=fun q _=>q*tail∈Submodule.span (dVZ L)
     (((ggd d t u w).image (gf9 a b d t):Finset (bdH L)):Set (bdH L)))
    ?_ ?_ ?_ ?_ hmem_y₁
   · intro q hq
     obtain⟨i,hi_rng,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hq)
     have hi_le:i≤d-t:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
     have hidx_mem:(i,r,m 1,m 2)∈ggd d t u w:=
      gfN.mpr ⟨hi_le,hrjl,hm12w,hm2⟩
     have hgen_eq:k1f a^i*k1f b^(d-t-i)*tail =
       gf9 a b d t (i,r,m 1,m 2):=by
      dsimp only[tail,gf9];ring
     rw[hgen_eq]
     exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hidx_mem))
   · rw[zero_mul];exact Submodule.zero_mem _
   · intro x y _ _ hx hy;rw[add_mul];exact Submodule.add_mem _ hx hy
   · intro c x _ hx;rw[smul_mul_assoc];exact Submodule.smul_mem _ c hx
theorem gfY {a b:(Polynomial L)×(Polynomial L)}
  (amJ:a.1*b.2-a.2*b.1≠0) {d t u w:ℕ} (htd:t≤d):
  (1:bdH L)∈Submodule.span (dVZ L)
   (((ggd d t u w).image (gf9 a b d t):Finset (bdH L)):Set (bdH L)):=by
 rw[ggb amJ htd]
 refine Submodule.subset_span ⟨0, ?_, ?_⟩
 · simp[gfj]
 · exact(congr_fun (MvPolynomial.monomial_zero' (R:=dVZ L) (σ:=Fin 4)) 1).trans
    (map_one MvPolynomial.C)
theorem k1o {E Γ₀:Type*} [Field E] [Algebra (dVZ L) E]
  [LinearOrderedCommGroupWithZero Γ₀]
  (v:Valuation E Γ₀) (hv_const:∀c:dVZ L,c≠0→v (algebraMap (dVZ L) E c)=1)
  (φ:bdH L →ₐ[dVZ L] E)
  {A B:Finset (bdH L)}
  (hspan:Submodule.span (dVZ L) (A:Set (bdH L)) =
   Submodule.span (dVZ L) (B:Set (bdH L))):
  A.sup (fun p=>v (φ p))=B.sup (fun p=>v (φ p)):=by
 have hle:∀(X Y:Finset (bdH L)),
   Submodule.span (dVZ L) (X:Set (bdH L)) ≤
    Submodule.span (dVZ L) (Y:Set (bdH L)) →
   X.sup (fun p=>v (φ p))≤Y.sup (fun p=>v (φ p)):=by
  intro X Y hXY
  refine Finset.sup_le fun p hp=> ?_
  have hpY:p∈Submodule.span (dVZ L) (Y:Set (bdH L)):=
   hXY (Submodule.subset_span (Finset.mem_coe.mpr hp))
  refine Submodule.span_induction
   (p:=fun q _=>v (φ q)≤Y.sup (fun r=>v (φ r))) ?_ ?_ ?_ ?_ hpY
  · intro q hq;exact Finset.le_sup (f:=fun r=>v (φ r)) (Finset.mem_coe.mp hq)
  · rw[map_zero,map_zero];exact zero_le
  · intro x y _ _ hx hy
    rw[map_add]
    exact(v.map_add (φ x) (φ y)).trans (max_le hx hy)
  · intro c x _ hx
    rw[Algebra.smul_def,map_mul,map_mul]
    by_cases hc:c=0
    · rw[hc,map_zero,map_zero,map_zero,zero_mul];exact zero_le
    · have hcomm:φ (algebraMap (dVZ L) (bdH L) c)=algebraMap (dVZ L) E c:=
       φ.commutes c
      rw[hcomm,hv_const c hc,one_mul];exact hx
 exact le_antisymm (hle A B hspan.le) (hle B A hspan.ge)
theorem ggc {E Γ₀:Type*} [Field E] [Algebra (dVZ L) E]
  [LinearOrderedCommGroupWithZero Γ₀]
  (v:Valuation E Γ₀) (hv_const:∀c:dVZ L,c≠0→v (algebraMap (dVZ L) E c)=1)
  (φ:bdH L →ₐ[dVZ L] E)
  {a b:(Polynomial L)×(Polynomial L)} (amJ:a.1*b.2-a.2*b.1≠0) {d t u w:ℕ} (htd:t≤d):
  ((ggd d t u w).image (gf9 a b d t)).sup (fun p=>v (φ p)) =
   ((k1p d t u w 0).toFinset.image
    (fun m=>MvPolynomial.monomial m (1:dVZ L))).sup (fun p=>v (φ p)):=by
 refine k1o v hv_const φ ?_
 rw[ggb amJ htd]
 congr 1
 ext p
 simp only[Finset.mem_coe,Finset.mem_image,Set.Finite.mem_toFinset,Set.mem_image]
end FourCapSubmodule
end
end bd8.gfi
