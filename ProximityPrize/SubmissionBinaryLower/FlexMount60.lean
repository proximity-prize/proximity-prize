import ProximityPrize.SubmissionBinaryLower.FlexSignal60
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial ubi Od
variable {L:Type} [Field L] [CharP L 2]
theorem fRp {h f B g:BiPoly L} (j:anM h f B g)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (bd:B.natDegree≤14) (gd:g.natDegree=0):
  (B.coeff 14).derivative=0:=by
 have hp:(h^2).natDegree=8:=by rw[natDegree_pow,hd]
 have fp:(f^2).natDegree≤10:=by rw[natDegree_pow];omega
 have hf:(h*f).natDegree≤9:=natDegree_mul_le.trans (by omega)
 have small (P:BiPoly L) (m:P.natDegree≤5):(J51 h f P).natDegree≤8+P.natDegree ∨ P.natDegree<2:=by
  by_cases a:P.natDegree<2
  ·exact .inr a
  left
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
    (natDegree_mul_le.trans ?_))
  ·have:=eKv P;omega
  ·have:=bBz P.derivative;have:=natDegree_derivative_le P;omega
  ·have:=natDegree_hasseDeriv_le P 2;omega
 have js (P:BiPoly L) (m:P.natDegree≤5):(J51 h f P).natDegree≤13:=by
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
    (natDegree_mul_le.trans ?_))
  ·have:=eKv P;omega
  ·have:=bBz P.derivative;have:=natDegree_derivative_le P;omega
  ·have:=natDegree_hasseDeriv_le P 2;omega
 have mh:(μ51 h f).natDegree≤17:=by
  have jh:=(small h (by omega)).resolve_right (by omega)
  have jf:=js f fd
  refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))<;>omega
 have dg:(g^2*μ51 h f).natDegree≤17:=natDegree_mul_le.trans (by rw[natDegree_pow,gd];omega)
 have y:B.derivative.natDegree≤12:=by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw[coeff_derivative]
  rcases Nat.eq_or_lt_of_le (show 13 ≤ i from hi) with rfl|le
  ·rw[←Nat.cast_succ,CharTwo.natCast_eq_mod];norm_num
  rw[coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
 have low:(f*B.derivative).natDegree≤17:=natDegree_mul_le.trans (by omega)
 have dx:(h*KN B).natDegree≤17:=by
  rw[show h*KN B=g^2*μ51 h f-f*B.derivative from eq_sub_of_add_eq j.db]
  exact (natDegree_sub_le _ _).trans (max_le dg low)
 rw[←coeff_dXBi]
 by_cases z:KN B=0
 ·rw[z,coeff_zero]
 rw[natDegree_mul j.hn z] at dx
 exact coeff_eq_zero_of_natDegree_lt (by omega)
end ProximityPrize.SubmissionBinaryLower.Gy
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
section
set_option maxHeartbeats 1600000 in
/-- After removing the fixed denominator, a GW QB aJ1 can
only retain half its degree in the degree m6l branch. -/
theorem lRh {F:Type} [Field F] [CharP F 2]
  {d:Om (FractionRing F[X])} (na:Ra (F:=F) d)
  (A a h:F[X][X]) (P Q R T:F[X]) (y:FractionRing F[X])
  (ad:a.natDegree=0) (bd:A.natDegree≤14) (hd:h.natDegree≤4)
  (nz:Q≠0) (rn:R≠0) (tn:T≠0) (XA:IsCoprime P Q)
  (ye:algebraMap F[X] _ Q*y=algebraMap F[X] _ P)
  (ej:eval₂RingHom (algebraMap F[X] _) y A=
    (eval₂RingHom (algebraMap F[X] _) y a)^2*(eval₂RingHom (algebraMap F[X] _) y h)^3*d.d2 y)
  (four:∃w:F[X],R=w^4) (qt:T∣Q) (qr:Q∣R*T)
  (cr:IsCoprime R T) (ca:IsCoprime R (A.coeff 14)):
  2*Q.natDegree≤R.natDegree+2*T.natDegree:=by
  let mapK:=algebraMap F[X] (FractionRing F[X])
  obtain ⟨D,qd⟩:=qt
  have dn:D≠0:=right_ne_zero_of_mul (qd ▸ nz:T*D≠0)
  have rd:D∣R:=by rw[qd,mul_comm T] at qr;exact (mul_dvd_mul_iff_right tn).mp qr
  have dt:=cr.of_isCoprime_of_dvd_left rd
  have dp:IsCoprime D P:=XA.symm.of_isCoprime_of_dvd_left ⟨T,qd.trans (mul_comm _ _)⟩
  have ac:=ca.of_isCoprime_of_dvd_left rd
  have dc:IsCoprime D (Push.form A 14 P Q):=by
    rw[Push.form,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one]
    have u:D∣∑ i∈Finset.range 14,A.coeff i*P^i*Q^(14-i):=by
      apply Finset.dvd_sum
      intro k hk
      exact dvd_mul_of_dvd_right ((show D∣Q from ⟨T,qd.trans (mul_comm _ _)⟩).trans
        (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne')) _
    obtain ⟨x,xx⟩:=u
    rw[xx,add_comm,mul_comm D]
    exact (ac.mul_right dp.pow_right).add_mul_right_right _
  have dv:Q∣R*T^4:=qr.trans (mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
  obtain ⟨U,hu⟩:=dv
  have rd2:mapK (R*T^4)*d.d2 y=mapK (hasseDeriv 2 (U*P)):=by
    have uu:mapK (R*T^4)*y=mapK (U*P):=by
      rw[hu,mul_comm Q,map_mul,mul_assoc,show mapK Q*y=mapK P from ye,map_mul]
    have e:=congrArg d.d2 uu
    rw[d.m2,na.map2 (U*P)] at e
    obtain ⟨w,q⟩:=four
    rw[q,←mul_pow,map_pow] at e ⊢
    simpa only[(d.awO _).1,(d.awO _).2.1,zero_mul,add_zero] using e
  have hdiv:Q^2∣R*T^4*Push.form A 14 P Q:=by
    refine ⟨Push.form a 0 P Q ^2*Push.form h 4 P Q ^3*hasseDeriv 2 (U*P),?_⟩
    apply IsFractionRing.injective F[X] (FractionRing F[X])
    change mapK _ = mapK _
    simp only [map_mul,map_pow] at rd2 ⊢
    rw[
      aUW _ _ bd nz ye,aUW _ _ ad.le nz ye,aUW _ _ hd nz ye,ej,←rd2]
    ring
  have hd2:D^2∣R:=by
    apply ((dt.pow_right (n:=4)).mul_right dc).pow_left.dvd_of_dvd_mul_right
    rw[←mul_assoc]
    exact (pow_dvd_pow_of_dvd (show D∣Q from ⟨T,qd.trans (mul_comm _ _)⟩) _).trans hdiv
  have u:=natDegree_le_of_dvd hd2 rn
  rw[natDegree_pow] at u
  rw[qd,natDegree_mul tn dn]
  omega

private theorem nvV (D:kA) (T G A B R:K[X])
 (a:D.gj 2=T^4*(G*A)) (b:D.gj 1=T^2*(G*B)) (c:D.gj 0=G*R):
 C ((μ T)^4*μ G)∣(D.f1.map μ).scaleRoots (μ T):=by
 apply (C_dvd_iff_dvd_coeff _ _).mpr
 intro i
 rw[coeff_scaleRoots,natDegree_map_eq_of_injective (Polynomial.map_injective ι (ι).injective),D.uhq,coeff_map]
 by_cases hi:i≤4
 ·interval_cases i
  ·rw[show D.f1.coeff 0=D.gj 0 from D.ukh 0,c,map_mul]
   exact ⟨μ R,by norm_num;ring⟩
  ·rw[D.co6 1 (by decide),map_zero,zero_mul];exact dvd_zero _
  ·rw[show D.f1.coeff 2=D.gj 1 from D.ukh 1,b,map_mul,map_mul,map_pow]
   exact ⟨μ B,by norm_num;ring⟩
  ·rw[D.co6 3 (by decide),map_zero,zero_mul];exact dvd_zero _
  ·rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2,a,map_mul,map_mul,map_pow]
   exact ⟨μ A,by norm_num;ring⟩
 rw[coeff_eq_zero_of_natDegree_lt (show D.f1.natDegree < i by rw[D.uhq];omega),map_zero,zero_mul]
 exact dvd_zero _

include N NL in
theorem mfm {ℓ:ℕ} (x:Pin f w g P Az)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.abB ↑U) (M:K[X]) (ur68:M∣p.r u.z)
  (limit:ℕ) (jS:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree)
  (pr:ugW (x.d u.z u.hz.mem).D U u.ac3 p.r (p.r u.z) v.t M
     (uez.SK v u.z) (2560+(x.d u.z u.hz.mem).D.n0+Df (x.d u.z u.hz.mem).D v.t))
  (tp:jZ.uh7 (x.d u.z u.hz.mem).D v.t)
  (pair:∀i∈U,∀j∈U,i≠j→IsCoprime v.t (u.ac3 i*p.r j+u.ac3 j*p.r i))
  (tz:v.t.natDegree≤5410)
  (avK:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1476421≤(uff D (u.ac3 y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Df D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.abB) (many:73000000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      aCE d D.f1 D.f0 A a 1300 V)
  (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000∧(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost (x.d u.z u.hz.mem).D≤2700000) (tu:cost (x.d u.z u.hz.mem).D≤380800)
  (ct:adH (x.d u.z u.hz.mem).D):
  let D:=(x.d u.z u.hz.mem).D
  let W:=1048575+uez.SK v u.z
  ∃Y₀:Finset K,70000000≤ Y₀.card ∧
  ∃R S:(↥Y₀)→ L[X],∃c:c4w W (cost D) (a.map μ) (A.map μ),
   aoV W c.G c.J 0 c.e (a.map μ) (A.map μ) R S ∧
   (∀i,(S i).natDegree≤(p.r u.z).natDegree-limit+v.t.natDegree) ∧
   (∀i,let y:=ψ (R i)/ψ (S i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
     V(y) (A.map μ)=(V(y) (a.map μ))^2*(V(y) (D.f1.map μ))^3*dL.d2 y) ∧
   (∀i,cvA D v.t (R i) (S i) ℓ) ∧
   (∀i,bNw (D.f1.map μ) (a.map μ) (μ v.t) (S i)) ∧
   (∀i,Push.form (D.f1.map μ) 4 (R i) (S i)≠0)∧aZq D v.t (p.r u.z) M ℓ R S∧
    (((∀z:K,∃w:K[X],p.r z=w^4)∨(∀j∈U,(p.r u.z).natDegree≤(EuclideanDomain.gcd (p.r j) (u.ac3 j)).natDegree))→c.e=14→∀i,
      2*(S i).natDegree≤(p.r u.z).natDegree+2*v.t.natDegree):=by
  intro D W
  change aCE d D.f1 D.f0 A a 1300 V at recov
  obtain ⟨T,ts,n,tracked⟩:=recov.clean
  obtain ⟨Y₁,ys₁,cy,ys'₁⟩:=KT inj (ts.trans sv)
  have n₀:a.coeff 0≠0:=by
   simpa only [ad] using (show a.coeff a.natDegree≠0 from leadingCoeff_ne_zero.mpr recov.LS.gn)
  obtain ⟨N₀⟩:=ugW.ftN ct tp
  obtain ⟨Y₂,s₂,n₂,pm⟩:=N₀.trim Y₁ u.ac3 p.r
    (fun i hi=>(pr.base _ (ys₁ hi)).2.2.2.2.1)
    (fun i hi j hj=>pair i (ys₁ hi) j (ys₁ hj))
  obtain ⟨Y₃,s₃,n₃,pc⟩:=N₀.m0W Y₂ u.ac3 p.r
    (fun i hi j hj=>pair i (ys₁ (s₂ hi)) j (ys₁ (s₂ hj)))
  let top71:=if A.coeff 14=0 then (1:K[X]) else A.coeff 14
  have n71:top71≠0:=by dsimp only[top71];split_ifs with h;exact one_ne_zero;exact h
  have d71:top71.natDegree≤(A.coeff 14).natDegree:=by unfold top71;split<;>simp
  obtain ⟨Y₀,s₀,ns,clean0⟩:=p.clean hq Y₃ (D.gj 2*a.coeff 0*top71) (mul_ne_zero (mul_ne_zero D.GV n₀) n71)
  have clean (i:K) (h:i∈Y₀):IsCoprime (p.r i) (D.gj 2*a.coeff 0):=(clean0 i h).of_mul_right_left
  have csub:Y₀⊆Y₁:=s₀.trans (s₃.trans s₂)
  have ys:=csub.trans ys₁
  have mys:Y₀.card≥70000000:=by
   have b:=(afM D).1
   have t:=natDegree_mul_le (p:=D.gj 2) (q:=a.coeff 0)
   have t71:=natDegree_mul_le (p:=D.gj 2*a.coeff 0) (q:=top71)
   have size71:(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost D≤2700000:=sz.2
   change cost D≤380800 at tu
   omega
  choose R S XA sn eq cap max hit more using fun i:↥Y₀=>u.jRU pr avK sub (ys i.property) limit (jS i (ys i.property))
  let r:=fun i:↥Y₀=>μ (R i)
  let s:=fun i:↥Y₀=>μ (S i)
  let y:=fun i:↥Y₀=>ψ (r i)/ψ (s i)
  have up (i:↥Y₀):
    y i=awl K L (u.abB i) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   eyP N NL (sn i) (eq i) (u.cx1 N x (sub (ys i.property)))
    (tracked _ (ys'₁ i (csub i.property)))
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have gn:a.map μ≠0:=fun z=>recov.LS.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
  obtain ⟨c⟩:=f4k gn ((natDegree_map_eq_of_injective mi a).trans ad) (natDegree_map_le.trans bd)
    (show 1048575≤ W from Nat.le_add_right _ _) (tu.trans (by decide))
  have eqs (i:↥Y₀):(s i).natDegree=(S i).natDegree:=natDegree_map_eq_of_injective (ι).injective _
  have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (r i) (s i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply dC9 ((_root_.map_ne_zero_iff μ mi).mpr (sn i)) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←urU]
   exact (_root_.map_ne_zero _).mpr (u.gbJ x (sub (ys i.property)))
  choose C₀ cr pa qb using fun i=>more i
  have rc (i:↥Y₀):IsCoprime (p.r u.z) (S i):=by
   have di:=pr.base i (ys i.property)
   exact (di.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right
     (by rw[qb i];exact dvd_mul_left _ _)
  have det (i j:↥Y₀):p.r u.z∣R i*S j-S i*R j:=by
   by_cases e:i=j
   ·rw[e,mul_comm,sub_self];exact dvd_zero _
   have dv:=(pr.pair _ (ys i.property) _ (ys j.property)
     (fun h=>e (Subtype.ext h))).2
   apply ((cr i).mul_right (cr j)).dvd_of_dvd_mul_left
   have t:=dvd_mul_of_dvd_left dv v.t
   rw[show (u.ac3 i*p.r j+u.ac3 j*p.r i)*v.t=
     u.ac3 i*(p.r j*v.t)+u.ac3 j*(p.r i*v.t) by ring,pa i,pa j,qb i,qb j] at t
   rw[sub_eq_add_neg,CharTwo.neg_eq]
   convert t using 1
   ring
  have ct₀ (i:↥Y₀):IsCoprime v.t (C₀ i):=
   (pc i (s₀ i.property)).of_isCoprime_of_dvd_right ⟨_,pa i⟩
  have dt₀ (i:↥Y₀):μ v.t∣s i:=by
   apply _root_.map_dvd μ
   exact (ct₀ i).dvd_of_dvd_mul_left (by rw[←qb i];exact dvd_mul_left _ _)
  have payT (i:↥Y₀):∃C₁ B₁:L[X],IsCoprime (μ v.t) C₁∧IsCoprime (μ v.t) B₁∧
    C₁^4*Push.form (D.f1.map μ) 4 (r i) (s i)=(μ v.t)^4*μ N₀.G*B₁:=by
   have h:Push.form D.f1 4 (R i) (S i)=acq D (R i) (S i):=by
    apply IsFractionRing.injective K[X] RatK
    rw[aUW _ _ D.uhq.le (sn i) (eq i).symm,(b4n D _ _ _ (eq i)).1]
   have hh:acq D (u.ac3 i) (p.r i*v.t)=C₀ i^4*acq D (R i) (S i):=by
    rw[pa i,qb i];unfold acq;ring
   refine ⟨μ (C₀ i),μ (N₀.form (u.ac3 i) (p.r i)),(ct₀ i).map μ,
     (pm i (s₃ (s₀ i.property))).map μ,?_⟩
   have k:=congrArg μ (hh.symm.trans (N₀.aXr _ _))
   rw[←h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.aGb] at k
   exact k
  have joined:aZq D v.t (p.r u.z) M ℓ r s:=by
   refine ⟨?_,fun i=>(rc i).map μ,?_,?_,pr.rc,
     fun i j=>dvd_sub (dvd_mul_of_dvd_right (dt₀ j) _) (dvd_mul_of_dvd_left (dt₀ i) _),
     ur68,⟨μ N₀.G,map_dvd μ N₀.gt,
     map_dvd μ (EuclideanDomain.dvd_gcd N₀.gt ⟨_,N₀.c⟩),nvV D _ _ _ _ _ N₀.a N₀.b N₀.c,payT⟩,dt₀⟩
   ·intro i
    have di:=pr.base i (ys i.property)
    have sig:=hSp (pa i) (qb i) di.2.2.1 (avK i (ys i.property))
    simp only[anH,target_eq,u0n]
    exact sig
   ·intro i j
    have a:=map_dvd μ (det i j)
    rw[map_sub,map_mul,map_mul] at a
    exact a
   intro i
   have h:Push.form D.f1 4 (R i) (S i)=acq D (R i) (S i):=by
    apply IsFractionRing.injective K[X] RatK
    rw[aUW _ _ D.uhq.le (sn i) (eq i).symm,(b4n D _ _ _ (eq i)).1]
   obtain ⟨M',fac,mr⟩:=(pr.graph i (ys i.property)).2.2
   have hh:acq D (u.ac3 i) (p.r i*v.t)=C₀ i^4*acq D (R i) (S i):=by
    rw[pa i,qb i];unfold acq;ring
   refine ⟨μ (C₀ i),μ M',(cr i).map μ,mr.symm.map μ,?_⟩
   have k:=congrArg μ (hh.symm.trans fac)
   rw[←h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.aGb] at k
   exact k
  have splitT (i:↥Y₀):bNw (D.f1.map μ) (a.map μ) (μ v.t) (s i):=by
   have x:=pr.base i (ys i.property)
   have div:S i∣p.r i*v.t:=⟨C₀ i,(qb i).trans (mul_comm _ _)⟩
   refine ⟨μ (p.r i),by rw[←map_mul];exact map_dvd μ div,
    (Polynomial.map_ne_zero_iff (ι).injective).mpr x.1,x.2.2.2.2.1.map μ,?_⟩
   rw[coeff_map,coeff_map,←map_mul]
   rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2]
   exact (clean i i.property).map μ
  have width71 (four:(∀z:K,∃w:K[X],p.r z=w^4)∨(∀j∈U,(p.r u.z).natDegree≤(EuclideanDomain.gcd (p.r j) (u.ac3 j)).natDegree)) (he:c.e=14) (i:↥Y₀):
      2*(s i).natDegree≤(p.r u.z).natDegree+2*v.t.natDegree:=by
    have di:=pr.base i (ys i.property)
    rcases four with four|full
    case inr =>
      let h:=EuclideanDomain.gcd (p.r i) (u.ac3 i)
      have ha:h∣C₀ i*R i:=by rw[←pa i];exact EuclideanDomain.gcd_dvd_right _ _
      have hb:h∣C₀ i*S i:=by rw[←qb i];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
      have hc:h∣C₀ i:=by
        obtain ⟨a,b,eh⟩:=XA i
        have k:=dvd_add (dvd_mul_of_dvd_right ha a) (dvd_mul_of_dvd_right hb b)
        rwa [show a*(C₀ i*R i)+b*(C₀ i*S i)=C₀ i*(a*R i+b*S i) by ring,eh,mul_one] at k
      have cn:C₀ i≠0:=left_ne_zero_of_mul (show C₀ i*S i≠0 from (qb i) ▸ mul_ne_zero di.1 v.tn)
      have bnd:=(full _ (ys i.property)).trans (natDegree_le_of_dvd hc cn)
      have len:=congrArg Polynomial.natDegree (qb i)
      rw[natDegree_mul di.1 v.tn,natDegree_mul cn (sn i),di.2.1] at len
      rw[eqs i]
      omega
    have ad' : (A.map μ).natDegree=14:=c.actual14 he
    have an : (A.map μ).coeff 14≠0:=by
      have bn:A.map μ≠0:=by intro z;rw[z,natDegree_zero] at ad';omega
      simpa only [ad'] using (show (A.map μ).coeff (A.map μ).natDegree≠0 from leadingCoeff_ne_zero.mpr bn)
    have ac:A.coeff 14≠0:=by intro h;apply an;rw[coeff_map,h,_root_.map_zero]
    have rc:IsCoprime (p.r i) (A.coeff 14):=by
      simpa only [top71,if_neg ac] using (clean0 i i.property).of_mul_right_right
    have sh:(μ (p.r i)).natDegree=(p.r u.z).natDegree:=by rw[coe_mapRingHom,natDegree_map];exact di.2.1
    have wp:∃w:L[X],μ (p.r i)=w^4:=by
      obtain ⟨w,hw⟩:=four i
      exact ⟨μ w,by rw[hw,map_pow]⟩
    have div:S i∣p.r i*v.t:=⟨C₀ i,(qb i).trans (mul_comm _ _)⟩
    have ns:s i≠0:=(_root_.map_ne_zero_iff μ mi).mpr (sn i)
    have sy:ψ (s i)*y i=ψ (r i):=by
      unfold y
      exact mul_div_cancel₀ _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] Ω)).mpr ns)
    have ww:=lRh NL (A.map μ) (a.map μ) (D.f1.map μ) (r i) (s i) (μ (p.r i)) (μ v.t) (y i)
      c.gd ad'.le ct.hc.le ns ((_root_.map_ne_zero_iff μ mi).mpr di.1)
      ((_root_.map_ne_zero_iff μ mi).mpr v.tn) ((XA i).map μ) sy (up i).2.2.2 wp (dt₀ i)
      (by rw[←map_mul];exact map_dvd μ div) (di.2.2.2.2.1.map μ) (by rw[coeff_map];exact rc.map μ)
    rw[sh,coe_mapRingHom,natDegree_map] at ww
    exact ww
  refine ⟨Y₀,mys,r,s,c,?_,fun i=>(eqs i).trans_le (by have h:=max i;omega),fun i=>(up i).2.2,hit,splitT,fn,joined,width71⟩
  refine c.assemble recov.LS.gn recov.rel (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (sn i))
   (fun i=>(XA i).map μ) ?_ (fun i=>(up i).2.1) ?_
  ·intro i
   rw[eqs]
   exact (natDegree_map_le (f:=ι)).trans (cap i)
  intro i j e
  change y i=y j at e
  rw[(up i).1,(up j).1] at e
  exact Subtype.ext (inj (ys i.property) (ys j.property) ((awl K L).injective e))
end
include N NL in
theorem fwj {ℓ:ℕ} (x:Pin f w g P Az) (le:ℓ≤(x.d u.z u.hz.mem).D.n0)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.abB ↑U) (M:K[X]) (ur68:M∣p.r u.z)
  (limit:ℕ) (jS:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree)
  (pr:ugW (x.d u.z u.hz.mem).D U u.ac3 p.r (p.r u.z) v.t M
     (uez.SK v u.z) (2560+(x.d u.z u.hz.mem).D.n0+Df (x.d u.z u.hz.mem).D v.t))
  (tp:jZ.uh7 (x.d u.z u.hz.mem).D v.t)
  (pair:∀i∈U,∀j∈U,i≠j→IsCoprime v.t (u.ac3 i*p.r j+u.ac3 j*p.r i))
  (tz:v.t.natDegree≤5410)
  (avK:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1476421≤(uff D (u.ac3 y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Df D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.abB) (many:73000000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      aCE d D.f1 D.f0 A a 1300 V)
  (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000∧(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost (x.d u.z u.hz.mem).D≤2700000) (tu:cost (x.d u.z u.hz.mem).D≤380800)
  (ct:adH (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  {s:pX (x.d u.z u.hz.mem).D} (t:DF s):
  ∃t₀:ah3 (x.d u.z u.hz.mem).D v.t (uez.SK v u.z) ((p.r u.z).natDegree-limit)
   dL (a.map μ) (A.map μ),aZq (x.d u.z u.hz.mem).D v.t (p.r u.z) M ℓ t₀.P t₀.Q ∧
    (((∀z:K,∃w:K[X],p.r z=w^4)∨(∀j∈U,(p.r u.z).natDegree≤(EuclideanDomain.gcd (p.r j) (u.ac3 j)).natDegree))→t₀.tier.e=14→∀i,
      2*(t₀.Q i).natDegree≤(p.r u.z).natDegree+2*v.t.natDegree):=by
  obtain ⟨Y₀,n,R,S,c,sh,qd,eq,aJH,clean,fn,joined,width71⟩:=
    u.mfm N NL x U sub inj M ur68 limit jS pr tp pair tz avK V sv many A a recov hq ad bd sz tu ct
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have e:A.natDegree≤ c.e:=by
   rw[←natDegree_map_eq_of_injective mi]
   exact c.bd
  have rn:=gaa t ct recov e
  have hc:=(fnp ct (uez.SK v u.z)).2.2.1
  refine ⟨⟨Y₀,n,R,S,c,⟨sh,ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,qd,eq,
    fun i=>le_trans (aJH i) (Nat.add_le_add_right (Nat.add_le_add_left le _) _),clean,v.tn,ct,cap,?_⟩,joined,width71⟩
  intro BO
  apply Gy.Od.ufD.b2p
  have fd:=(natDegree_map_eq_of_injective mi _).symm.trans_le ct.fc
  have ad:=(natDegree_map_eq_of_injective mi _).symm.trans c.gd
  rw[coeff_map,coe_mapRingHom,derivative_map,Gy.fRp recov.LS (x.d u.z u.hz.mem).D.uhq fd (e.trans BO.le) ad,Polynomial.map_zero]
