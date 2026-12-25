import ProximityPrize.SubmissionBinaryLower.FourthPoleMixed48
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
section
def shiftCol (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ):=(taylor (C y) Q).coeff k
theorem shiftClip (Q:BiPoly (Polynomial K)) (x:K) (y:K[X]) (k h:ℕ)
  (ord:OrdGE Q x y h):
  ((X-C x)^(h-k)).map C∣shiftCol Q y k:=by
 have H:X^(h-k)∣ (shiftCol Q y k).comp (X+C (C x)):=by
  refine X_pow_dvd_iff.mpr fun i hi=>?_
  have e:=ord i k (by omega)
  rw[←lineShiftHom_apply] at e
  unfold lineShiftHom at e
  rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map] at e
  exact e
 obtain ⟨R,hr⟩:=H
 refine ⟨R.comp (X-C (C x)),?_⟩
 have e:=congrArg (fun P:K[X][X]=>P.comp (X-C (C x))) hr
 simp only[comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at e
 rw[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,e]
theorem shiftSpec (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ) (z:K):
  (shiftCol Q y k).map (evalRingHom z) =
   (taylor (C (y.eval z)) (specialize Q z)).coeff k:=by
 have e:specialize ((taylor (C y)) Q) z =
   (taylor (C (y.eval z))) (specialize Q z):=by
  rw[taylor_apply,taylor_apply]
  unfold specialize
  rw[Polynomial.map_comp,Polynomial.map_add,map_X,map_C]
  rw[Polynomial.coe_mapRingHom,map_C,Polynomial.coe_evalRingHom]
 rw[shiftCol,←spec_coeff,e]
theorem shiftExpand (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ):
  shiftCol Q y k = ∑n∈Finset.range (Q.natDegree+1),
   Q.coeff n*C ((n.choose k:K[X])*y^(n-k)):=by
 unfold shiftCol
 conv_lhs=> rw[Q.as_sum_range_C_mul_X_pow]
 simp only[map_sum,finset_sum_coeff]
 apply Finset.sum_congr rfl
 intro n _
 rw[C_mul_X_pow_eq_monomial,taylor_coeff,hasseDeriv_monomial,eval_monomial,
  map_mul,map_pow,map_natCast]
 ring
theorem shiftBounds (Q:BiPoly (Polynomial K)) (y:K[X]) (k m top J q:ℕ)
  (qd:Q.natDegree≤ J) (yd:y.natDegree≤ q)
  (bd:∀i,(Q.coeff i).natDegree≤ m)
  (zz:∀i j,((Q.coeff i).coeff j).natDegree≤ top):
  (shiftCol Q y k).natDegree≤ m∧∀j,((shiftCol Q y k).coeff j).natDegree≤ top+q*J:=by
 rw[shiftExpand]
 constructor
 ·apply natDegree_sum_le_of_forall_le
  intro n _
  exact (natDegree_mul_C_le _ _).trans (bd n)
 intro j
 rw[finset_sum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro n hn
 replace hn:=Finset.mem_range.mp hn
 rw[coeff_mul_C]
 refine natDegree_mul_le.trans (Nat.add_le_add (zz n j) ?_)
 refine natDegree_mul_le.trans ?_
 rw[natDegree_natCast,zero_add,natDegree_pow,mul_comm q]
 exact Nat.mul_le_mul (by omega) yd
end
section
variable {I:Type*}
section
def siteLoc (x:I↪K) (U:Finset I) (h k:ℕ):K[X]:=
 (∏i∈U,(X-C (x i)))^(h-k)
theorem siteLoc_nz (x:I↪K) (U:Finset I) (h k:ℕ):
  siteLoc x U h k≠0:=
 pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _=>X_sub_C_ne_zero _))
theorem siteLoc_deg (x:I↪K) (U:Finset I) (h k:ℕ):
  (siteLoc x U h k).natDegree=(h-k)*U.card:=by
 rw[siteLoc,natDegree_pow,natDegree_prod _ _ (fun i _=> X_sub_C_ne_zero _)]
 simp
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem site_clip (Q:BiPoly (Polynomial K)) (D J W top h k j u:ℕ)
  (x:I↪K) (y:I→ K[X]) (U:Finset I)
  (ord:∀i∈U,OrdGE Q (x i) (y i) h) (yd:∀i,(y i).natDegree≤ q)
  (qd:Q.natDegree≤ J) (bd:∀i,(Q.coeff i).natDegree≤ W)
  (zz:∀i l,((Q.coeff i).coeff l).natDegree≤ top)
  (dt:top+q*J≤ q*D) (size:d+2*(W+D*d)< g.S.card*d) (hd:j≤ D) (hu:u< q)
  (hi:∀i,k < i → ∀z∈g.S,g.r z^(j+1)∣(specialize Q z).coeff i):
  siteLoc x U h k∣g.jet D j u (Q.coeff k):=by
 unfold siteLoc
 rw[←Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 ·intro l _ i _ e
  exact (isCoprime_X_sub_C_of_isUnit_sub
   (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (x.injective.ne e)))).pow
 intro i hi'
 obtain ⟨qm,hQ⟩:=shiftBounds Q (y i) k W top J q qd (yd i) bd zz
 refine g.jet_via_shift D j W (Q.coeff k) (shiftCol Q (y i) k) _
  (fun l=>(zz k l).trans (by omega)) (fun l=>(hQ l).trans dt)
  (bd k) qm size hd ?_ (shiftClip Q _ _ _ _ (ord i hi')) u hu
 intro z hz
 rw[shiftSpec,←spec_coeff]
 exact dvd_sub_comm.mp (tail_change (specialize Q z) _ _ _ (fun l hl=>hi l hl z hz))
end Graph
end
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem gate [Fintype K] (D s a J w W top h:ℕ) (A:K[X]) (n:ℕ→ℕ)
  (x:I↪K) (y:I→ K[X]) (U:Finset I) (yd:∀i,(y i).natDegree≤ q)
  (dt:top+q*J≤ q*D) (nz:A≠0)
  (room:∀k≤ J,A.natDegree+(h-k)*U.card+n k≤ Fintype.card K)
  (size:d+2*(A.natDegree+(W+D*d))< g.S.card*d) (hd:5*a≤ D)
  (capacity:∀k≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k):
  ∃T:BiPoly (Polynomial K) →ₗ[K] (rows s a J q n→ K), ∀F G:ContactPoly (Polynomial K),
   F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0→s%2=0 →
   (∀z∈g.S,∃μ:K[X],Nonempty (Frame (g.r z) A μ (evalZContact F z))) →
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
   Q.natDegree≤ J→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
   (∀k,(Q.coeff k).natDegree≤ W-w*k) →
   (∀i∈U,OrdGE Q (x i) (y i) h) →
   T Q=0 → ∀z∈g.S,∀k,g.r z^(5*a)∣(specialize Q z).coeff k:=by
 let L:=siteLoc x U h
 have adeg (k:ℕ):(A^(k%2)).natDegree≤ A.natDegree:=by
  rcases (show k%2=0∨k%2=1 by omega) with e|e<;>simp[e]
 have pos (k:ℕ) (_:k≤ J):A^(k%2)*L k≠0:=mul_ne_zero (pow_ne_zero _ nz) (siteLoc_nz _ _ _ _)
 have size' (k:ℕ) (_:k≤ J):d+2*((A^(k%2)).natDegree+(W-w*k+D*d))< g.S.card*d:=by
  have:=adeg k
  omega
 have room' (k:ℕ) (hk:k≤ J):(A^(k%2)*L k).natDegree+n k≤ Fintype.card K:=by
  refine le_trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (adeg k) (le_refl _))) (le_refl _)) ?_
  unfold L
  rw[siteLoc_deg]
  exact room k hk
 obtain ⟨T,tests⟩:=g.mixed D s a J A L (fun k=>W-w*k) n pos room' size' hd
  (fun k hk=>by unfold L;rw[siteLoc_deg];exact capacity k hk)
 refine ⟨T,?_⟩
 intro F G fdeg gdeg df dg even frame Q eq qd zm xm ord zero
 refine tests F G fdeg gdeg df dg even frame Q eq qd
  (fun k _ i=>(zm k i).trans (by omega)) (fun k _=>xm k) ?_ zero
 intro k hk hi j hj u hu
 refine g.site_clip Q D J W top h k j u x y U ord yd qd
  (fun i=>(xm i).trans (Nat.sub_le _ _)) zm dt (by omega) (by omega) hu ?_
 exact fun i hh z hz=>(pow_dvd_pow _ (by omega:j+1≤5*a)).trans (hi i hh z hz)
end Graph
end
namespace Fixed
section
open B6402MissedFibres
theorem dd (P:K[X]):P.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw[CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw[CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
theorem dxx (Q:BiPoly K):dXBi (dXBi Q)=0:=by
 apply Polynomial.ext
 intro k
 rw[coeff_dXBi,coeff_dXBi,dd,coeff_zero]
theorem dxy (Q:BiPoly K):dXBi Q.derivative=(dXBi Q).derivative:=by
 apply Polynomial.ext
 intro k
 rw[coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
  derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]
def projection (e:K[X]) (Q:BiPoly K):=Q+C e*dXBi Q
theorem recover (t e:K[X]) (h f Q:BiPoly K) (fl:flow f h Q=0)
  (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
  (p:ℕ) (pr:C (t^p)∣projection e Q):
  C (t^p)∣Q:=by
 have E:h*dXBi Q=f*Q.derivative:=by
  unfold flow at fl
  exact (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
 have D:=congrArg dXBi E
 rw[dXBi_mul,dXBi_mul,fx,dxx,dxy,zero_mul,mul_zero,zero_add,add_zero] at D
 have H:projection e h*dXBi Q=f*(projection e Q).derivative:=by
  rw[projection,projection,derivative_add,derivative_C_mul]
  linear_combination E+C e*D
 have dp:C (t^p)∣(projection e Q).derivative:=by
  obtain ⟨U,hu⟩:=pr
  rw[hu,derivative_C_mul]
  exact dvd_mul_right _ _
 have cp:IsCoprime (C (t^p)) (projection e h):=by
  rw[map_pow]
  exact cop.pow_left
 have dq:=cp.dvd_of_dvd_mul_left (H.symm ▸ (dvd_mul_of_dvd_right dp f))
 exact (dvd_add_left (dvd_mul_of_dvd_right dq (C e))).mp pr
theorem proj_coeff (e:K[X]) (Q:BiPoly K) (k:ℕ):
  (projection e Q).coeff k=Q.coeff k+e*(Q.coeff k).derivative:=by
 rw[projection,coeff_add,coeff_C_mul,coeff_dXBi]
theorem proj_coprime (e t:K[X]) (h:BiPoly K)
  (high:∀k:ℕ,k≠0→ t^2∣h.coeff k)
  (cop:IsCoprime t (h.coeff 0+e*(h.coeff 0).derivative)):
  IsCoprime (C t) (projection e h):=by
 let c:=h.coeff 0+e*(h.coeff 0).derivative
 have dv:C t∣projection e h-C c:=by
  refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro k
  rw[coeff_sub,proj_coeff]
  by_cases hk:k=0
  ·simp[c,hk]
  rw[coeff_C_of_ne_zero hk,sub_zero]
  obtain ⟨A,eq⟩:=high k hk
  rw[eq,derivative_mul,derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,
   zero_mul,zero_mul,zero_add]
  have vt:t∣t^2:=dvd_pow (dvd_refl _) (by decide)
  exact dvd_add (dvd_mul_of_dvd_left vt _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left vt _) _)
 obtain ⟨U,eq⟩:=dv
 rw[sub_eq_iff_eq_add.mp eq,add_comm,mul_comm (C t)]
 exact (cop.map C).add_mul_right_right U
end
section
theorem even_pow (t:K[X]) (n:ℕ):(t^(2*n)).derivative=0:=by
 rw[derivative_pow,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul,
  map_zero,zero_mul,zero_mul]
theorem mod_flat (P T:K[X]) (monic:Monic T) (pd:P.derivative=0) (td:T.derivative=0):
  (P%ₘT).derivative=0:=by
 by_contra rn
 have E:T∣(P%ₘT).derivative:=by
  rw[modByMonic_eq_sub_mul_div,derivative_sub,pd,derivative_mul,td,zero_mul,zero_add,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)
 have dn:P%ₘT≠0:=fun e=>rn (by rw[e,derivative_zero])
 have ord:=degree_modByMonic_lt P monic
 rw[degree_eq_natDegree dn,degree_eq_natDegree monic.ne_zero,Nat.cast_lt] at ord
 exact ord.not_ge ((natDegree_le_of_dvd E rn).trans
  ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))
def span (e:K[X]) (P:K[X]):=P+e*P.derivative
theorem span_flat (e P:K[X]) (de:e.derivative=1):(span e P).derivative=0:=by
 rw[span,derivative_add,derivative_mul,dd,de,one_mul,mul_zero,add_zero,CharTwo.add_self_eq_zero]
theorem span_dvd (e P t:K[X]) (l:ℕ) (d:t^(2*l)∣P):t^(2*l)∣span e P:=by
 obtain ⟨Q,rfl⟩:=d
 rw[span,derivative_mul,even_pow,zero_mul,zero_add]
 exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem slice_cancel (e P t:K[X]) (l n:ℕ) (de:e.derivative=1)
  (dl:t^(2*l)∣P) (monic:Monic t)
  (test:∀i:Fin ((n-l)*t.natDegree),
   ((span e P)%ₘ(t^(2*n))).coeff (2*(l*t.natDegree+i))=0):
  t^(2*n)∣span e P:=by
 by_cases le:n≤ l
 ·exact (pow_dvd_pow _ (by omega:2*n≤2*l)).trans (span_dvd e P t l dl)
 have hd:=span_dvd e P t l dl
 let R:=(span e P)%ₘ(t^(2*n))
 have mon:=monic.pow (2*n)
 have flat:R.derivative=0:=mod_flat _ _ mon (span_flat _ _ de) (even_pow _ _)
 apply (modByMonic_eq_zero_iff_dvd mon).mp
 change R=0
 by_contra rn
 have div:t^(2*l)∣R:=by
  unfold R
  rw[modByMonic_eq_sub_mul_div]
  exact dvd_sub hd (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 have low:=natDegree_le_of_dvd div rn
 have high:degree R< degree (t^(2*n)):=degree_modByMonic_lt _ mon
 rw[degree_eq_natDegree rn,degree_eq_natDegree mon.ne_zero,Nat.cast_lt,natDegree_pow] at high
 rw[natDegree_pow] at low
 have eq:R.coeff R.natDegree=0:=by
  rcases (show ∃m:ℕ,R.natDegree=2*m∨R.natDegree=2*m+1 from ⟨R.natDegree/2,by omega⟩)
    with ⟨m,hm|hm⟩
  ·rw[mul_assoc] at low high
   have h:m-l*t.natDegree<(n-l)*t.natDegree:=by rw[Nat.sub_mul];omega
   have e:=test ⟨_,h⟩
   change R.coeff (2*(l*t.natDegree+(m-l*t.natDegree)))=0 at e
   rwa [show 2*(l*t.natDegree+(m-l*t.natDegree))=R.natDegree by omega] at e
  ·have h:=congrArg (fun Q:K[X]=>Q.coeff (2*m)) flat
   simp only[coeff_derivative,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,
    CharTwo.two_eq_zero (R:=K),zero_mul,zero_add,mul_one] at h
   rwa [hm]
 exact leadingCoeff_ne_zero.mpr rn eq
end
section
def specL (z:K):BiPoly (Polynomial K) →ₗ[K] BiPoly K where
 toFun Q:=specialize Q z
 map_add' _ _:=Polynomial.map_add _
 map_smul' c Q:=by
  apply Polynomial.ext
  intro k
  simp only[spec_coeff,RingHom.id_apply,Polynomial.coeff_smul]
  apply Polynomial.ext
  intro j
  simp only[coeff_map,Polynomial.coeff_smul,coe_evalRingHom,eval_smul,smul_eq_mul]
theorem reconstruction {ι:Type*} [Fintype ι] (z:ι↪K) (P:K[X][X])
  (size:∀i,(P.coeff i).natDegree< Fintype.card ι):
  P=∑j:ι,((P.map (evalRingHom (z j))).map C)*C (Lagrange.basis Finset.univ z j):=by
 apply Polynomial.ext
 intro i
 have H:=Lagrange.eq_interpolate (s:=Finset.univ) (v:=z) z.injective.injOn
  (f:=P.coeff i) (degree_le_natDegree.trans_lt (by rw[Finset.card_univ,Nat.cast_lt];exact size i))
 rw[Lagrange.interpolate_apply] at H
 simp only[finset_sum_coeff,coeff_mul_C,coeff_map,coe_evalRingHom]
 exact H
theorem interpolate {ι:Type*} [Fintype ι] (z:ι↪K) (Q:BiPoly (Polynomial K)) (t:K[X])
  (size:∀k i,((Q.coeff k).coeff i).natDegree< Fintype.card ι)
  (div:∀i:ι,C t∣specialize Q (z i)):
  C (t.map C)∣Q:=by
 refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 rw[reconstruction z _ (size k)]
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left ?_ _
 have h:=(C_dvd_iff_dvd_coeff _ _).mp (div i) k
 rw[spec_coeff] at h
 obtain ⟨U,hu⟩:=h
 rw[hu,Polynomial.map_mul]
 exact dvd_mul_right _ _
end
section
def Taper (t:K[X]) (P:BiPoly K) (m:ℕ):= ∀k,t^(k-m)∣P.coeff k
namespace Taper
variable {t:K[X]} {P Q:BiPoly K} {d e:ℕ}
theorem small (pd:P.natDegree≤ d):Taper t P d:=by
 intro k
 by_cases h:k≤ d
 ·rw[Nat.sub_eq_zero_of_le h,pow_zero]
  exact one_dvd _
 rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< k)]
 exact dvd_zero _
theorem mul (p:Taper t P d) (q:Taper t Q e):Taper t (P*Q) (d+e):=by
 intro k
 rw[coeff_mul]
 refine Finset.dvd_sum fun u hu=>?_
 have h:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hu
 have H:=mul_dvd_mul (p u.1) (q u.2)
 rw[←pow_add] at H
 exact (pow_dvd_pow _ (by omega:k-(d+e)≤ u.1-d+(u.2-e))).trans H
theorem pow (n:ℕ) (p:Taper t P d):Taper t (P^n) (n*d):=by
 induction n with
 | zero=> rw[pow_zero];exact small (by simp)
 | succ n ih=> rw[pow_succ,Nat.succ_mul];exact ih.mul p
theorem res (F G:ContactPoly K) (s J:ℕ) (sj:s≤ J)
  (h:Taper t (F.coeff 1) 0) (f:Taper t (F.coeff 0) 1)
  (td:∀j,(G.coeff j).natDegree≤ J-j):
  Taper t (F.resultant G 1 s) J:=by
 rw[resultant_deg1_char2]
 intro k
 rw[finset_sum_coeff]
 refine Finset.dvd_sum fun j hj=>?_
 have bound:=Finset.mem_range.mp hj
 have H:=((small (td j)).mul (f.pow j)).mul (h.pow (s-j))
 rw[show J-j+j*1+(s-j)*0=J by omega] at H
 exact H k
end Taper
open B6402MissedFibres
