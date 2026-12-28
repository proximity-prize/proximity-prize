import ProximityPrize.SubmissionBinaryLower.FlexSignal60
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
section
set_option maxHeartbeats 1600000 in
/-- After removing the fixed denominator, a fourth power pencil can
only retain half its degree in the degree fourteen branch. -/
theorem uCGW {F:Type} [Field F] [CharP F 2]
  {d:Hasse (FractionRing F[X])} (na:Native (F:=F) d)
  (A a h:F[X][X]) (P Q R T:F[X]) (y:FractionRing F[X])
  (ad:a.natDegree=0) (bd:A.natDegree≤14) (hd:h.natDegree≤4)
  (nz:Q≠0) (rn:R≠0) (tn:T≠0) (cop:IsCoprime P Q)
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
  have dp:IsCoprime D P:=cop.symm.of_isCoprime_of_dvd_left ⟨T,qd.trans (mul_comm _ _)⟩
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
    simpa only[(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,add_zero] using e
  have hdiv:Q^2∣R*T^4*Push.form A 14 P Q:=by
    refine ⟨Push.form a 0 P Q ^2*Push.form h 4 P Q ^3*hasseDeriv 2 (U*P),?_⟩
    apply IsFractionRing.injective F[X] (FractionRing F[X])
    change mapK _ = mapK _
    simp only [map_mul,map_pow] at rd2 ⊢
    rw[
      frmRat _ _ bd nz ye,frmRat _ _ ad.le nz ye,frmRat _ _ hd nz ye,ej,←rd2]
    ring
  have hd2:D^2∣R:=by
    apply ((dt.pow_right (n:=4)).mul_right dc).pow_left.dvd_of_dvd_mul_right
    rw[←mul_assoc]
    exact (pow_dvd_pow_of_dvd (show D∣Q from ⟨T,qd.trans (mul_comm _ _)⟩) _).trans hdiv
  have u:=natDegree_le_of_dvd hd2 rn
  rw[natDegree_pow] at u
  rw[qd,natDegree_mul tn dn]
  omega

include N NL in
theorem uD1A {ℓ:ℕ} (x:Pin f w g P Az)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X]) (ur68:M∣p.r u.z)
  (limit:ℕ) (cut:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (pr:ugW (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (uez.excess v u.z) (2081+(x.d u.z u.hz.mem).D.n0+ucL (x.d u.z u.hz.mem).D v.t))
  (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
  (pair:∀i∈U,∀j∈U,i≠j→IsCoprime v.t (u.numer i*p.r j+u.numer j*p.r i))
  (tz:v.t.natDegree≤5000)
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1476980≤(uff D (u.numer y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:73000000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      Recovered d D.f1 D.f0 A a 1300 V)
  (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000∧(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost (x.d u.z u.hz.mem).D≤2700000) (tu:cost (x.d u.z u.hz.mem).D≤364000)
  (ct:ChartNative47 (x.d u.z u.hz.mem).D):
  let D:=(x.d u.z u.hz.mem).D
  let W:=1048575+uez.excess v u.z
  ∃Y₀:Finset K,70000000≤ Y₀.card ∧
  ∃R S:(↥Y₀)→ L[X],∃c:Vert W (cost D) (a.map μ) (A.map μ),
   Sheet W c.G c.J 0 c.e (a.map μ) (A.map μ) R S ∧
   (∀i,(S i).natDegree≤(p.r u.z).natDegree-limit+v.t.natDegree) ∧
   (∀i,let y:=ψ (R i)/ψ (S i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
     V(y) (A.map μ)=(V(y) (a.map μ))^2*(V(y) (D.f1.map μ))^3*dL.d2 y) ∧
   (∀i,hasHits D v.t (R i) (S i) ℓ) ∧
   (∀i,SplitT (D.f1.map μ) (a.map μ) (μ v.t) (S i)) ∧
   (∀i,Push.form (D.f1.map μ) 4 (R i) (S i)≠0)∧Joined60 D v.t (p.r u.z) M ℓ R S∧
    (((∀z:K,∃w:K[X],p.r z=w^4)∨(∀j∈U,(p.r u.z).natDegree≤(EuclideanDomain.gcd (p.r j) (u.numer j)).natDegree))→c.e=14→∀i,
      2*(S i).natDegree≤(p.r u.z).natDegree+2*v.t.natDegree):=by
  intro D W
  change Recovered d D.f1 D.f0 A a 1300 V at recov
  obtain ⟨T,ts,n,tracked⟩:=recov.clean
  obtain ⟨Y₁,ys₁,cy,ys'₁⟩:=labels inj (ts.trans sv)
  have n₀:a.coeff 0≠0:=by
   simpa only [ad] using (show a.coeff a.natDegree≠0 from leadingCoeff_ne_zero.mpr recov.jet.gn)
  obtain ⟨N₀⟩:=ugW.uAi7 ct tp
  obtain ⟨Y₂,s₂,n₂,pm⟩:=N₀.trim Y₁ u.numer p.r
    (fun i hi=>(pr.base _ (ys₁ hi)).2.2.2.2.1)
    (fun i hi j hj=>pair i (ys₁ hi) j (ys₁ hj))
  obtain ⟨Y₃,s₃,n₃,pc⟩:=N₀.uDyo Y₂ u.numer p.r
    (fun i hi j hj=>pair i (ys₁ (s₂ hi)) j (ys₁ (s₂ hj)))
  let top71:=if A.coeff 14=0 then (1:K[X]) else A.coeff 14
  have n71:top71≠0:=by dsimp only[top71];split_ifs with h;exact one_ne_zero;exact h
  have d71:top71.natDegree≤(A.coeff 14).natDegree:=by unfold top71;split<;>simp
  obtain ⟨Y₀,s₀,ns,clean0⟩:=p.clean hq Y₃ (D.gj 2*a.coeff 0*top71) (mul_ne_zero (mul_ne_zero D.ucc n₀) n71)
  have clean (i:K) (h:i∈Y₀):IsCoprime (p.r i) (D.gj 2*a.coeff 0):=(clean0 i h).of_mul_right_left
  have csub:Y₀⊆Y₁:=s₀.trans (s₃.trans s₂)
  have ys:=csub.trans ys₁
  have mys:Y₀.card≥70000000:=by
   have b:=(degABC D).1
   have t:=natDegree_mul_le (p:=D.gj 2) (q:=a.coeff 0)
   have t71:=natDegree_mul_le (p:=D.gj 2*a.coeff 0) (q:=top71)
   have size71:(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost D≤2700000:=sz.2
   change cost D≤364000 at tu
   omega
  choose R S cop sn eq cap max hit more using fun i:↥Y₀=>u.one44 pr strong sub (ys i.property) limit (cut i (ys i.property))
  let r:=fun i:↥Y₀=>μ (R i)
  let s:=fun i:↥Y₀=>μ (S i)
  let y:=fun i:↥Y₀=>ψ (r i)/ψ (s i)
  have up (i:↥Y₀):
    y i=liftRat K L (u.tag47 i) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote N NL (sn i) (eq i) (u.tagD51 N x (sub (ys i.property)))
    (tracked _ (ys'₁ i (csub i.property)))
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
  obtain ⟨c⟩:=vert_of gn ((natDegree_map_eq_of_injective mi a).trans ad) (natDegree_map_le.trans bd)
    (show 1048575≤ W from Nat.le_add_right _ _) (tu.trans (by decide))
  have eqs (i:↥Y₀):(s i).natDegree=(S i).natDegree:=natDegree_map_eq_of_injective (ι).injective _
  have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (r i) (s i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply form_nz ((_root_.map_ne_zero_iff μ mi).mpr (sn i)) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←urU]
   exact (_root_.map_ne_zero _).mpr (u.tagH51 x (sub (ys i.property)))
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
   rw[show (u.numer i*p.r j+u.numer j*p.r i)*v.t=
     u.numer i*(p.r j*v.t)+u.numer j*(p.r i*v.t) by ring,pa i,pa j,qb i,qb j] at t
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
   have h:Push.form D.f1 4 (R i) (S i)=liftH D (R i) (S i):=by
    apply IsFractionRing.injective K[X] RatK
    rw[frmRat _ _ D.uhq.le (sn i) (eq i).symm,(hom51 D _ _ _ (eq i)).1]
   have hh:liftH D (u.numer i) (p.r i*v.t)=C₀ i^4*liftH D (R i) (S i):=by
    rw[pa i,qb i];unfold liftH;ring
   refine ⟨μ (C₀ i),μ (N₀.form (u.numer i) (p.r i)),(ct₀ i).map μ,
     (pm i (s₃ (s₀ i.property))).map μ,?_⟩
   have k:=congrArg μ (hh.symm.trans (N₀.hform _ _))
   rw[←h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.form_map] at k
   exact k
  have joined:Joined60 D v.t (p.r u.z) M ℓ r s:=by
   refine ⟨?_,fun i=>(rc i).map μ,?_,?_,pr.rc,
     fun i j=>dvd_sub (dvd_mul_of_dvd_right (dt₀ j) _) (dvd_mul_of_dvd_left (dt₀ i) _),
     ur68,⟨μ N₀.G,map_dvd μ N₀.gt,
     map_dvd μ (EuclideanDomain.dvd_gcd N₀.gt ⟨_,N₀.c⟩),payT⟩,dt₀⟩
   ·intro i
    have di:=pr.base i (ys i.property)
    have sig:=uBGH (pa i) (qb i) di.2.2.1 (strong i (ys i.property))
    simp only[wage,target_eq,u0n]
    exact sig
   ·intro i j
    have a:=map_dvd μ (det i j)
    rw[map_sub,map_mul,map_mul] at a
    exact a
   intro i
   have h:Push.form D.f1 4 (R i) (S i)=liftH D (R i) (S i):=by
    apply IsFractionRing.injective K[X] RatK
    rw[frmRat _ _ D.uhq.le (sn i) (eq i).symm,(hom51 D _ _ _ (eq i)).1]
   obtain ⟨M',fac,mr⟩:=(pr.graph i (ys i.property)).2.2
   have hh:liftH D (u.numer i) (p.r i*v.t)=C₀ i^4*liftH D (R i) (S i):=by
    rw[pa i,qb i];unfold liftH;ring
   refine ⟨μ (C₀ i),μ M',(cr i).map μ,mr.symm.map μ,?_⟩
   have k:=congrArg μ (hh.symm.trans fac)
   rw[←h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.form_map] at k
   exact k
  have splitT (i:↥Y₀):SplitT (D.f1.map μ) (a.map μ) (μ v.t) (s i):=by
   have x:=pr.base i (ys i.property)
   have div:S i∣p.r i*v.t:=⟨C₀ i,(qb i).trans (mul_comm _ _)⟩
   refine ⟨μ (p.r i),by rw[←map_mul];exact map_dvd μ div,
    (Polynomial.map_ne_zero_iff (ι).injective).mpr x.1,x.2.2.2.2.1.map μ,?_⟩
   rw[coeff_map,coeff_map,←map_mul]
   rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2]
   exact (clean i i.property).map μ
  have width71 (four:(∀z:K,∃w:K[X],p.r z=w^4)∨(∀j∈U,(p.r u.z).natDegree≤(EuclideanDomain.gcd (p.r j) (u.numer j)).natDegree)) (he:c.e=14) (i:↥Y₀):
      2*(s i).natDegree≤(p.r u.z).natDegree+2*v.t.natDegree:=by
    have di:=pr.base i (ys i.property)
    rcases four with four|full
    case inr =>
      let h:=EuclideanDomain.gcd (p.r i) (u.numer i)
      have ha:h∣C₀ i*R i:=by rw[←pa i];exact EuclideanDomain.gcd_dvd_right _ _
      have hb:h∣C₀ i*S i:=by rw[←qb i];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
      have hc:h∣C₀ i:=by
        obtain ⟨a,b,eh⟩:=cop i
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
    have ww:=uCGW NL (A.map μ) (a.map μ) (D.f1.map μ) (r i) (s i) (μ (p.r i)) (μ v.t) (y i)
      c.gd ad'.le ct.hc.le ns ((_root_.map_ne_zero_iff μ mi).mpr di.1)
      ((_root_.map_ne_zero_iff μ mi).mpr v.tn) ((cop i).map μ) sy (up i).2.2.2 wp (dt₀ i)
      (by rw[←map_mul];exact map_dvd μ div) (di.2.2.2.2.1.map μ) (by rw[coeff_map];exact rc.map μ)
    rw[sh,coe_mapRingHom,natDegree_map] at ww
    exact ww
  refine ⟨Y₀,mys,r,s,c,?_,fun i=>(eqs i).trans_le (by have h:=max i;omega),fun i=>(up i).2.2,hit,splitT,fn,joined,width71⟩
  refine c.assemble recov.jet.gn recov.rel (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (sn i))
   (fun i=>(cop i).map μ) ?_ (fun i=>(up i).2.1) ?_
  ·intro i
   rw[eqs]
   exact (natDegree_map_le (f:=ι)).trans (cap i)
  intro i j e
  change y i=y j at e
  rw[(up i).1,(up j).1] at e
  exact Subtype.ext (inj (ys i.property) (ys j.property) ((liftRat K L).injective e))
end
include N NL in
theorem uAmd {ℓ:ℕ} (x:Pin f w g P Az) (le:ℓ≤(x.d u.z u.hz.mem).D.n0)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X]) (ur68:M∣p.r u.z)
  (limit:ℕ) (cut:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (pr:ugW (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (uez.excess v u.z) (2081+(x.d u.z u.hz.mem).D.n0+ucL (x.d u.z u.hz.mem).D v.t))
  (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
  (pair:∀i∈U,∀j∈U,i≠j→IsCoprime v.t (u.numer i*p.r j+u.numer j*p.r i))
  (tz:v.t.natDegree≤5000)
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1476980≤(uff D (u.numer y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:73000000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      Recovered d D.f1 D.f0 A a 1300 V)
  (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000∧(A.coeff 14).natDegree+(a.coeff 0).natDegree+cost (x.d u.z u.hz.mem).D≤2700000) (tu:cost (x.d u.z u.hz.mem).D≤364000)
  (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  {s:ubh (x.d u.z u.hz.mem).D} (t:Twin s):
  ∃t₀:Survey (x.d u.z u.hz.mem).D v.t (uez.excess v u.z) ((p.r u.z).natDegree-limit)
   dL (a.map μ) (A.map μ),Joined60 (x.d u.z u.hz.mem).D v.t (p.r u.z) M ℓ t₀.P t₀.Q ∧
    (((∀z:K,∃w:K[X],p.r z=w^4)∨(∀j∈U,(p.r u.z).natDegree≤(EuclideanDomain.gcd (p.r j) (u.numer j)).natDegree))→t₀.tier.e=14→∀i,
      2*(t₀.Q i).natDegree≤(p.r u.z).natDegree+2*v.t.natDegree):=by
  obtain ⟨Y₀,n,R,S,c,sh,qd,eq,hits,clean,fn,joined,width71⟩:=
    u.uD1A N NL x U sub inj M ur68 limit cut pr tp pair tz strong V sv many A a recov hq ad bd sz tu ct
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have e:A.natDegree≤ c.e:=by
   rw[←natDegree_map_eq_of_injective mi]
   exact c.bd
  have rn:=hres44 t ct recov e
  have hc:=(uAaE ct (uez.excess v u.z)).2.2.1
  exact ⟨⟨Y₀,n,R,S,c,⟨sh,ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,qd,eq,
    fun i=>le_trans (hits i) (Nat.add_le_add_right (Nat.add_le_add_left le _) _),clean,v.tn,ct,cap⟩,joined,width71⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end
section
section ProofsCashHit70
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

def idle70 (D:ubN):L→ℕ:=Function.extend point (fun i=>if D.k i=0 then 1 else 0) (fun _=>0)
theorem u2K (D:ubN) (i:I):
 idle70 D (point i)=if D.k i=0 then 1 else 0:=point_inj.extend_apply _ _ _
theorem u7T (D:ubN) {x:L} (off:¬∃i,point i=x):
 idle70 D x=0:=Function.extend_apply' _ _ _ off
def zero70 (D:ubN):Option L→ℕ
 | none=>0
 | some x=>idle70 D x
theorem uBQZ (V:Finset L) (inc:spots⊆V):
 (∑x∈places V,(zero70 D x:ℝ))=D.n0:=by
 rw[on_grid inc _ (by simp[zero70]) (fun x off=>by simp[zero70,u7T D off])]
 simp only[zero70,u2K,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
 rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 unfold n0;congr 2

theorem uCbR (ct:ChartNative47 D) (j:I) (kj:D.k j=0)
 (P:K[X]) (graph:D.f0.eval P=D.f1.eval P*P.derivative)
 (hit:(μ P).eval (point j)=ι (D.y j)):
 (D.f1.eval P).eval (BinaryIRSProfile.domain j)≠0:=by
 obtain ⟨m,hm,_,_,u⟩:=ct.low j (by omega)
 obtain rfl:m=0:=by omega
 have hz (q:BiPoly K) (eq:(q.eval P).eval (BinaryIRSProfile.domain j)=0):
   OrdinaryOrder (shiftBi (point j) (ι (D.y j)) (q.map μ)) (0+1):=by
  intro i k h
  obtain rfl:i=0:=by omega
  obtain rfl:k=0:=by omega
  rw[shiftBi,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=Polynomial.eval_map_apply (f:=evalRingHom (0:L)) (x:=compRingHom (C (point j)+X) (μ P)) (p:=(q.map μ).map (compRingHom (C (point j)+X)))
  simp only[coe_evalRingHom] at e
  have e':eval 0 ((C (ι (D.y j))):L[X])=eval 0 ((compRingHom (C (point j)+X)) (μ P)):=by
    rw[eval_C,coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero,hit]
  rw[←coe_evalRingHom,←Polynomial.eval_map_apply,coe_evalRingHom,e',e,
    Polynomial.eval_map_apply,Polynomial.eval_map_apply,
    coe_compRingHom,eval_comp,eval_add,eval_C,eval_X,add_zero]
  change eval (ι (BinaryIRSProfile.domain j)) ((q.eval P).map ι)=0
  rw[eval_map_apply,eq,map_zero]
 intro z
 exact u.elim (fun n=>n (hz D.f0 (by rw[graph,eval_mul,z,zero_mul]))) (fun n=>n (hz D.f1 z))

theorem uCDs (ct:ChartNative47 D) (P:K[X])
 (graph:D.f0.eval P=D.f1.eval P*P.derivative) (j:I) (kj:D.k j=0)
 (hit:(μ P).eval (point j)=ι (D.y j)):
 valueG 1048575 (4*1048575+cost D) 4 (D.f1.map μ) (fun _:Unit=>μ P) (fun _=>1) (some (point j)) ()=0:=by
 unfold valueG up dn
 apply rootMultiplicity_eq_zero
 change eval 0 _≠0
 rw[show uni (1:L[X]).natDegree 1 (some (point j))=1 by simp[uni],form_one _ _ _
    (show (Push.chart 1048575 (4*1048575+cost D) (D.f1.map μ) (some (point j))).natDegree≤4 from
      natDegree_map_le.trans ct.hc.le)]
 change eval 0 (((D.f1.map μ).map (shifted (point j))).eval (shifted (point j) (μ P)))≠0
 rw[Polynomial.eval_map_apply,Polynomial.eval_map_apply]
 change eval 0 (taylor (point j) ((D.f1.eval P).map ι))≠0
 rw[taylor_eval,zero_add,point,eval_map_apply]
 exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (uCbR ct j kj P graph hit)

theorem uCXk (P:K[X]) (ℓ:ℕ)
 (many:1479061≤(uff D P 1 1).card+(ℓ+2081)):
 (1476980:ℝ)-ℓ≤∑j:I,((wage (fun _:Unit=>μ P) (fun _=>1) (target D) (marksLow D 1) (some (point j)) ():ℝ)+
 (wage (fun _:Unit=>μ P) (fun _=>1) (target D) (idle70 D) (some (point j)) ():ℝ)):=by
 let J:=uff D P 1 1
 change 1479061≤J.card+(ℓ+2081) at many
 have h:(1476980:ℝ)≤(J.card:ℝ)+ℓ:=by exact_mod_cast (by omega:1476980≤J.card+ℓ)
 apply le_trans (sub_le_iff_le_add.mpr h)
 rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[←Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i; exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
 refine Finset.sum_le_sum fun i _=>?_
 by_cases hi:i∈J
 ·obtain ⟨_,_,e⟩:=Finset.mem_filter.mp hi
  rw[eval_one,mul_one] at e
  have eq:(μ P).eval (point i)=ι (D.y i):=by
   change (P.map ι).eval _=_
   rw[point,eval_map_apply,e]
  simp only[hi,if_true,wage,target_eq,eval_one,mul_one,eq,u0n,u2K,badgeLow]
  clear * - D i
  by_cases h:D.k i=0
  ·simp [h]
  have v:2≤D.k i∨D.k i=1:=by omega
  simp [h,v]
 rw[if_neg hi];positivity
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsCashHit70

section ProofsPole69
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucn ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
section
variable {j:ℕ} {y:E}
include N in
private theorem uC8m (j:ℕ):
 ∃a b:L[X], φ X*d.d1 (φ (X^j))=φ a*φ (X^j) ∧
   φ X^2*d.d2 (φ (X^j))=φ b*φ (X^j):=by
 have ax:hasseDeriv 2 (X:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_X];simp
 induction j with
 | zero =>
   have ac:hasseDeriv 2 (1:L[X])=0:=by ext i;rw[hasseDeriv_coeff,coeff_one];simp
   refine ⟨0,0,?_,?_⟩
   ·rw[N.map1,pow_zero,hasseDeriv_one,derivative_one,map_zero,mul_zero,zero_mul]
   rw[N.map2,pow_zero,ac,map_zero,mul_zero,zero_mul]
 | succ j ih =>
   obtain ⟨a,b,ha,hb⟩:=ih
   refine ⟨a+1,b+a,?_,?_⟩
   ·rw[pow_succ,map_mul,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,map_add,map_one]
    linear_combination φ X*ha
   rw[pow_succ X j,map_mul,d.m2,N.map1 X,N.map2 X,ax,map_zero,hasseDeriv_one,derivative_X,map_one,map_add]
   linear_combination φ X*ha + φ X*hb

include N in
theorem uCQ2 (j:ℕ) (T:L[X]):
 ∃A B C₀:L[X], ∀ y:E,high j (y+φ T) →
  high (j+2) (φ X^2*d.d2 y+φ A*φ X*d.d1 y+φ B*y+φ C₀):=by
 obtain ⟨a,b,ha,hb⟩:=uC8m N j
 refine ⟨-a,a^2-b,X^2*hasseDeriv 2 T+(-a)*X*hasseDeriv 1 T+(a^2-b)*T,?_⟩
 intro y hy
 obtain ⟨p,q,qn,eq⟩:=hy
 have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
   (by intro h;rw[h,eval_zero] at qn;exact qn rfl)
 let z:=φ p/φ q
 have er:φ q*z=φ p:=mul_div_cancel₀ _ n
 have reg:high 0 z:=⟨p,q,qn,by rwa [pow_zero,one_mul]⟩
 have h:y+φ T=φ (X^j)*z:=by
  apply mul_left_cancel₀ n
  rw[eq,map_mul,mul_left_comm,er]
 have d1:=congrArg d.d1 h
 have d2:=congrArg d.d2 h
 rw[map_add,d.m1,N.map1] at d1
 rw[map_add,d.m2,N.map2] at d2
 have w:=high.mul (high.axis (K:=L) (j+2)) (usU N reg).2
 rw[pow_add,map_mul,map_pow _ _ 2,Nat.add_zero] at w
 convert w using 1
 simp only [map_add,map_mul,map_neg,map_sub,map_pow _ _ 2]
 linear_combination φ X^2*d2 - φ a*φ X*d1 + (φ a^2-φ b)*h +
    (φ X*d.d1 z-φ a*z)*ha + z*hb
end
section
variable {I:Type} [Nonempty I] {P Q:I→ L[X]} {B:L[X][X]} {r:L[X]} {v j n:ℕ}
private theorem uAbC {y:I→ FractionRing L[X]}
 (un:∀i,(Q i).eval 0≠0) (det:∀i k,X^j∣P i*Q k-Q i*P k)
 (ye:∀i,φ (Q i)*y i=φ (P i)):∃T:L[X],∀i,high (K:=L) j (y i+φ T):=by
 let k:=Classical.arbitrary I
 have reg:high 0 (y k):=divreg (un k) (by rw[ye];exact high.basic _)
 obtain ⟨T,ht⟩:=approxTag j reg
 refine ⟨T,?_⟩
 intro i
 have hi:high j (y i-y k):=by
  apply divreg (un i)
  apply divreg (un k)
  have h:=hpoly (det i k)
  rw[map_sub,map_mul,map_mul,←ye,←ye] at h
  convert h using 1
  ring
 simpa only [←add_assoc,sub_add_cancel] using hi.add ht
include N in
theorem uDCL {y:I→ FractionRing L[X]} (un:∀i,(Q i).eval 0≠0) (det:∀i k,X^j∣P i*Q k-Q i*P k)
 (hd:h.natDegree≤4) (fd:f.natDegree≤5) (bd:B.natDegree≤14)
 (dv:0<v) (rk:X^(2*v)∣r) (ye:∀i,φ (Q i)*y i=φ (P i))
 (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
 (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
 (kh:∀i,X^n∣form h 4 (P i) (Q i)):
 ∃G:BiPoly L,G.natDegree≤14 ∧ G.coeff 14=B.coeff 14 ∧ resultant h G 4 14=resultant h B 4 14 ∧
  (1<v→B.map (evalRingHom 0)≠0→G.map (evalRingHom 0)≠0) ∧
  ∀i,X^(3*n+2*v+j)∣form G 14 (P i) (Q i):=by
 obtain ⟨T,hit⟩:=uAbC un det ye
 obtain ⟨a,b,c,k⟩:=uCQ2 N j T
 obtain ⟨p,hp⟩:=rk
 let q:=X^(2*v-2)*p
 have q2:(X:L[X])^2*q=r:=by
  dsimp only[q]
  rw[←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega:2≤2*v),hp]
 let F:BiPoly L:=C (a*X)*f+h*(C b*X+C c)
 let D:BiPoly L:=C q*(h*F)
 have df:F.natDegree≤5:=by
  have u:(C b*X+C c).natDegree≤1:=by
   refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
   ·exact (natDegree_mul_le).trans (by simp)
   simp
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans fd)
    (natDegree_mul_le.trans (by omega)))
 have dd:D.natDegree≤9:=(natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
 have du:(h*D).natDegree≤13:=natDegree_mul_le.trans (by omega)
 have dg:(B+h*D).natDegree≤14:=(natDegree_add_le _ _).trans (max_le bd (by omega))
 refine ⟨B+h*D,dg,?_,?_,?_,?_⟩
 ·rw[coeff_add,coeff_eq_zero_of_natDegree_lt (by omega:(h*D).natDegree<14),add_zero]
 ·exact resultant_add_mul_right _ _ _ _ _ (by omega) hd
 ·intro hv bn
  have q0:q.eval 0=0:=by simp[q,zero_pow (by omega:2*v-2≠0)]
  simpa [D,q0] using bn
 intro i
 have nz:Q i≠0:=by intro h;have:=un i;rw[h,eval_zero] at this;contradiction
 apply formPay nz (ye i) dg
 have hv:=valForm (un i) nz (ye i) hd (kh i)
 have hq:high (2*v-2) (φ q):=hpoly (dvd_mul_right _ _)
 have u:=(hq.mul (hv.pow 3)).mul (k (y i) (hit i))
 rw[show 2*v-2+n*3+(j+2)=3*n+2*v+j by omega] at u
 convert u using 1
 dsimp only [D,F]
 simp only [map_add,map_mul]
 rw[recov,←q2,map_mul,map_pow,slo]
 simp only [coe_eval₂RingHom,eval₂_C,eval₂_X,map_mul]
 ring
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]} {B:L[X][X]} {M:I→ℕ}
theorem uAsE (pos:0<Fintype.card I) (bd:B.natDegree≤14)
  (pr:B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (D:ℕ) (cap:∀i,D≤M i) (raw:∀i,X^D∣form B 14 (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  (D:ℝ)≤14*(1/n)^2*∑i,∑j,kernel P Q M i j:=by
 intro n
 let zero:I→ℕ:=fun _=>0
 let demand:I→ℕ:=fun _=>D
 have one (i:I):form (1:L[X][X]) 0 (P i) (Q i)=1:=by simp[form]
 have unitRoot : rootMultiplicity (0:L) (1:L[X])=0:=rootMultiplicity_eq_zero (by simp[IsRoot])
 have data:Inputs 1 B 0 14 P Q zero demand M:=by
  refine ⟨by simp,one_ne_zero,bd,by simp,.inl (by simp),qn,pq,?_,?_,?_,?_⟩
  ·intro i;rw[one];exact one_ne_zero
  ·intro i;rw[one,unitRoot]
  ·intro i;simpa only[zero,demand,mul_zero,zero_add] using cap i
  ·intro i
   refine ⟨B,bd,one_dvd _,fun _=>rfl,fun j _=>?_⟩
   simpa only[zero,demand,mul_zero,zero_add] using raw j
 have sealed65:Seal (1:L[X][X]) B 0 14 P Q zero demand:=by
  intro i
  refine ⟨B,bd,one_dvd _,rfl,fun _=>rfl,fun j _=>?_⟩
  simpa only[zero,demand,mul_zero,zero_add] using raw j
 have v:=data.uBO3 (p:=zero) (w:=0) (V:=D) (c:=0)
  (fun i=>Nat.zero_le _) (.inl (fun i=>rfl)) (fun i=>by simp[zero,demand])
  (fun _=>⟨pr,sealed65⟩) 0 (14/3/n) (by norm_num)
 have np:0<n:=by unfold n;exact_mod_cast pos
 have er:resultant (1:L[X][X]) B 0 14=1:=by simp
 rw[er] at v
 simp only[zero,Nat.cast_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   unitRoot] at v
 have nz:n≠0:=ne_of_gt np
 rw[show (Fintype.card I:ℝ)=n from rfl] at v
 push_cast at v
 field_simp at v ⊢
 linarith only[v]

end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]} {B:L[X][X]} {c v j:ℕ}
theorem uCRs (P Q:I→ L[X]) (M:I→ℕ) (j:ℕ) (low:∀i,12*j≤M i) (i l:I):
 11*kernel P Q (fun i=>M i+j) i l+(j:ℝ)≤12*kernel P Q M i l ∨
 kernel P Q (fun i=>M i+j) i l=kernel P Q M i l:=by
 have ai:=low i
 have al:=low l
 unfold kernel
 split
 ·left
  exact_mod_cast (show 11*min (M i+j) (M l+j)+j≤12*min (M i) (M l) by omega)
 by_cases small:(P i*Q l-Q i*P l).rootMultiplicity 0≤min (M i) (M l)
 ·right
  exact_mod_cast (show min (min (M i+j) (M l+j)) ((P i*Q l-Q i*P l).rootMultiplicity 0)=min (min (M i) (M l)) ((P i*Q l-Q i*P l).rootMultiplicity 0) by omega)
 left
 exact_mod_cast (show 11*min (min (M i+j) (M l+j)) ((P i*Q l-Q i*P l).rootMultiplicity 0)+j≤
    12*min (min (M i) (M l)) ((P i*Q l-Q i*P l).rootMultiplicity 0) by omega)
theorem uCRt (P Q:I→ L[X]) (M:I→ℕ) (j:ℕ) (low:∀i,12*j≤M i)
 (ke:∀i l,(j:ℝ)≤kernel P Q M i l):
 let n:ℝ:=Fintype.card I
 11*(∑i,∑l,kernel P Q (fun i=>M i+j) i l)+n*n*j≤12*(∑i,∑l,kernel P Q M i l):=by
 intro n
 have v(i l:I):11*kernel P Q (fun i=>M i+j) i l+(j:ℝ)≤12*kernel P Q M i l:=by
  rcases uCRs P Q M j low i l with h|h
  ·exact h
  rw[h];linarith only[ke i l]
 have p:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
   Finset.sum_le_sum (s:=Finset.univ) fun l _=>v i l
 simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,mul_assoc,n] using p

theorem uBgO {n j u v r K K' R t:ℝ} (np:0<n) (jj:0≤j) (vv:0≤v)
 (uu:0≤u) (rr:0≤r) (det:n*n*j≤K) (comp:11*K'+n*n*j≤12*K)
 (lead:r≤t) (pr:v≤j ∨ r=0)
 (vol:13*j+3*u+2*v≤14*(1/n)^2*K'+r)
 (fee:6*((14/3)/n)*(n*(4*j+u))+28/3*v+14/3*j-R-3*((14/3)/n)^2*K'≤2/3*r):
  6*((89/10)/n)*(n*(4*j+u))+17271/1000*v-R-3*((89/10)/n)^2*K≤
   31*u-7071/100*j+t/(500/2317):=by
 have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
 have cp:11*((1/n)^2*K')+j≤12*((1/n)^2*K):=by field_simp;linarith only[comp]
 have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
 have sq (q:ℝ) (x:ℝ):3*(q/n)^2*x=3*q^2*((1/n)^2*x):=by ring
 rw[eq,sq] at fee ⊢
 rcases pr with pr|pr<;>linarith only[k,cp,fee,vol,lead,pr,jj,uu,vv,rr]
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]} {B:L[X][X]} {c v j u:ℕ}
namespace Outside
theorem uBcC (pos:0<Fintype.card I)
  (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤14)
  (rn:resultant (C (X^c)*h) B 4 14 ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:1<v→ B.map (evalRingHom 0)≠0) (top:B.coeff 14≠0)
  (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*(4*j+u)+2*v+j) ∣form B 14 (P i) (Q i))
  (val:∀i,rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))=4*j+u)
  (ke:∀i l,(j:ℝ)≤kernel P Q (fun _=>3*(4*j+u)+2*v) i l)
  (jp:0<j):
  let n:ℝ:=Fintype.card I
  6*((89/10)/n)*(n*(4*j+u))+17271/1000*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)-3*((89/10)/n)^2*
     (∑i,∑l,kernel P Q (fun _=>3*(4*j+u)+2*v) i l)
    ≤31*u-7071/100*j+((B.coeff 14).rootMultiplicity 0:ℝ)/(500/2317):=by
  intro n
  let a:I→ℕ:=fun _=>4*j+u
  let M:I→ℕ:=fun _=>3*(4*j+u)+2*v
  let M':I→ℕ:=fun i=>M i+j
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(val i).symm.trans (charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=primitiveFactor bn
  have sp:v≤j∨r=0:=by
   by_cases hv:v≤j
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have tr:r≤(B.coeff 14).rootMultiplicity 0:=by
   apply (le_rootMultiplicity_iff top).mpr
   rw[fac,coeff_C_mul,C_0,sub_zero]
   exact dvd_mul_right _ _
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤14:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 14≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v+j-r
  let k:=r-(3*c+2*v+j)
  have net:V+r=3*c+2*v+j+k:=by unfold V k;omega
  have dv (i:I):X^(M' i-r)∣form G 14 (P i) (Q i):=by
   have z:=raw i
   rw[fac,formC] at z
   by_cases small:M' i≤r
   ·rw[Nat.sub_eq_zero_of_le small,pow_zero];exact one_dvd _
   apply (mul_dvd_mul_iff_left (pow_ne_zero r (X_ne_zero (R:=L)))).mp
   rwa[←pow_add,Nat.add_sub_of_le (by omega:r≤M' i)]
  have re:Repair h (C (X^k)*G) 14 P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro hp
    rw[show k=0 by unfold V at hp;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have di:=dv i
   have ei:=eq i
   dsimp only [M',M,a] at di ei
   rw[formC]
   apply dvd_trans (pow_dvd_pow X (show 3*b i+V≤k+(3*(4*j+u)+2*v+j-r) by omega))
   rw[pow_add]
   exact mul_dvd_mul_left _ di
  have m (i:I):3*b i+V+0*0≤M' i:=by
   have ei:=eq i
   dsimp only [a] at ei
   unfold M' M V
   omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 ((14/3)/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 14):ℝ)+(c:ℝ)*14+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 14)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 14)+c*14+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 14)+4*k by have:=(costs rn0 k).2;omega)
  have te:n*(4*(j:ℝ)+u)=(∑i,(b i:ℝ))+n*c:=by
   have z:∑i,(a i:ℝ)=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
   simpa only[a,n,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using z
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  have sum:(V:ℝ)+r=3*c+2*v+j+k:=by exact_mod_cast net
  have hq:6*((14/3)/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*((14/3)/n)*(n*(4*j+u))-28*c+28/3*V:=by rw[te];field_simp;ring
  rw[hq] at q
  norm_num at q cost
  have dm:n*n*j≤∑i,∑l,kernel P Q M i l:=by
   have a:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun l _=>ke i l
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,mul_assoc] using a
  have km:=uCRt P Q M j (by intro i;dsimp[M];omega) ke
  refine uBgO np (by positivity) (by positivity) (by positivity) (Nat.cast_nonneg r) dm km
     (by exact_mod_cast tr) (by exact_mod_cast sp) ?_ ?_
  ·have x:=uAsE (P:=P) (Q:=Q) (M:=M') pos gd pr qn pq
     (3*(4*j+u)+2*v+j-r) (by intro i;unfold M' M;omega) dv
   have z:13*j+3*u+2*v≤3*(4*j+u)+2*v+j-r+r:=by omega
   exact le_trans (by exact_mod_cast z) (add_le_add_left x (r:ℝ))
  linarith only [q,cost,sum,Nat.cast_nonneg (α:=ℝ) k]
end Outside
end
section
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]} {w G H J e:ℕ} {g B:BiPoly L}
namespace Frame
include N in
theorem pole69 (a:Frame w G H J e g h B P Q)
 (pos:0<Fintype.card I) (he:e=14) (x:L) (j u:ℕ)
 (jp:0<j) (vp:0<varG w G g (some x))
 (p:Option L→ I→ℕ) (pe:p (some x)=fun _=>0)
 (val:∀i,valueG w H 4 h P Q (some x) i=4*j+u)
 (ke:∀i l,(j:ℝ)≤metric w G H g h P Q p (some x) i l)
 (un:∀i,(dn Q (some x) i).eval 0≠0)
 (det:∀i l,X^j∣up w P Q (some x) i*dn Q (some x) l-dn Q (some x) i*up w P Q (some x) l)
 (top:B.coeff 14≠0) (fd:f.natDegree≤5)
 (eq:∀i,let y:=φ (P i)/φ (Q i)
     V(y) f=V(y) h*d.d1 y ∧ V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y):
 let n:ℝ:=Fintype.card I
 6*(ueJ e/n)*(∑i,(valueG w H 4 h P Q (some x) i:ℝ))+uhc e*varG w G g (some x)-
  varRes w H J e h B (some x)-3*(ueJ e/n)^2*(∑i,∑l,metric w G H g h P Q p (some x) i l)
  ≤31*u-7071/100*j+urT e (chart w J B (some x)):=by
 subst e
 intro n
 letI:Nonempty I:=Fintype.card_pos_iff.mp pos
 have nh:=chart_ne a.hSheet.gn w H (some x)
 obtain ⟨c,U,fac,pr⟩:=primitiveFactor nh.1
 have hd:=nh.2.trans a.hd
 have bd:(chart w J B (some x)).natDegree≤14:=natDegree_map_le.trans a.sheet.bd
 have rn:=a.chart_rn (some x)
 have fn (i:I):form (chart w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i)≠0:=by
  rw[up,dn,form_place 4 a.hc (a.sheet.pd i)]
  exact uni_ne (a.fn i) _ _
 have kh(i:I):X^(4*j+u)∣form (chart w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i):=by
  rw[← val i,valueG]
  simpa using pow_rootMultiplicity_dvd (form (chart w H h (some x)) 4 (up w P Q (some x) i) (dn Q (some x) i)) (0:L)
 obtain ⟨rk,y,ye,sl,recov⟩:=a.uAFl x N eq
 obtain ⟨D,dd,dt,de,dp,dk⟩:=uDCL N un det hd.le (natDegree_map_le.trans fd) bd vp rk ye sl recov kh
 have top':D.coeff 14≠0:=by rw[dt,coeChart];exact uni_ne top _ _
 have dp':1<varG w G g (some x)→D.map (evalRingHom 0)≠0:=fun p=>dp p (a.posPrim _ vp)
 have same:capV (valueG w H 4 h P Q (some x)) (p (some x)) (varG w G g (some x))=
     fun _=>3*(4*j+u)+2*varG w G g (some x):=by funext i;rw[capV,val,pe];simp
 unfold metric at ke ⊢
 rw[same]
 simp only[same] at ke
 have sum:(∑i,(valueG w H 4 h P Q (some x) i:ℝ))=n*(4*j+u):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,n]
 rw[sum,varRes,←de]
 unfold urT
 rw[if_pos rfl,←dt]
 rw[←de] at rn
 unfold valueG at val
 rw[fac] at hd rn fn val ⊢
 exact Outside.uBcC pos hd dd rn pr dp' top' (fun i=>uni_ne (a.sheet.qn i) _ _)
    (a.sheet.local_pair _) fn dk val ke jp
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end ProofsPole69
end
