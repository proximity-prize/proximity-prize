import ProximityPrize.SubmissionBinaryLower.FourthMotionToll48
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
section
theorem van_dvd {a b:K[X]} {x:L₀} (xa:zmap x a=0) (ab:a∣b):zmap x b=0:=
 zero_dvd_iff.mp (xa ▸ map_dvd (zmap x) ab)
theorem dsq (a:K[X]):(a^2).derivative=0:=by
 rw[derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul]
theorem derivative_flat_dvd (t g:K[X]) (k:ℕ) (h:t^(2*k)∣g):t^(2*k)∣g.derivative:=by
 obtain ⟨b,hb⟩:=h
 rw[hb,derivative_mul,show (t^(2*k)).derivative=0 by
  rw[mul_comm,pow_mul,dsq],zero_mul,zero_add]
 exact dvd_mul_right _ _
structure Charges (D:KerD45Data) (t:K[X]):Prop where
 a:t^4∣D.gj 2
 b:t^2∣D.gj 1
 m1:t∣Mi D 1
 m2:t^3∣Mi D 2
 ct:ChartNative47 D
 jet: ∃u:K[X],t∣u∧u∣t∧u≠0∧Jet50 D u
namespace Charges
variable {t:K[X]} (c:Charges D t)
include c
theorem ad:t^4∣(D.gj 2).derivative:=derivative_flat_dvd t _ 2 c.a
theorem bd:t^2∣(D.gj 1).derivative:=derivative_flat_dvd t _ 1 c.b
theorem simple (x:L₀) (tx:zmap x t=0) (cx:zmap x (D.gj 0)=0):
  zmap x (D.gj 0).derivative≠0:=by
 have v {r:K[X]} {k:ℕ} (h:0< k) (v:t^k∣r):zmap x r=0:=van_dvd tx ((dvd_pow_self _ h.ne').trans v)
 exact primitive_at c.ct x (v (by decide) c.a) (v (by decide) c.b) cx
  (v (by decide) c.ad) (v (by decide) c.bd) (van_dvd tx c.m1) (v (by decide) c.m2)
theorem shape:Pole48.Fixed.Shape t D.F:=by
 have e1:D.F.coeff 1=D.f1:=by rw[KerD45Data.f1]
 have e0:D.F.coeff 0=D.f0:=by rw[KerD45Data.f0]
 have th (k:ℕ):t^(k-0)∣D.f1.coeff k:=by
  rw[h0]
  simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
  refine dvd_add (dvd_add ?_ ?_) ?_
  ·split_ifs with h
   ·subst k;exact c.a
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.b
   ·exact dvd_zero _
  split_ifs with h
  ·subst k;exact one_dvd _
  ·exact dvd_zero _
 constructor
 ·rw[e1,e0]
  obtain ⟨u,tu,ut,un,jet⟩:=c.jet
  obtain ⟨pj⟩:=pole_reduce50 un jet (fun x ex=>c.simple x (van_dvd ex ut))
  obtain ⟨H,hp⟩:=pole_expand50 pj
  exact ⟨H,relief_down50 hp tu⟩
 ·rw[e1];exact th
 ·intro k
  rw[e0,Projective47.f0,show C (D.gj 0).derivative*X=C (D.gj 0).derivative*(X:K[X][X])^1 by simp]
  simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
  refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
  ·split_ifs with h
   ·subst k;exact one_dvd _
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;rw[show 2-1=1 by decide,pow_one];exact c.m1
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.m2
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact one_dvd _
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.bd
   ·exact dvd_zero _
  split_ifs with h
  ·subst k;exact c.ad
  ·exact dvd_zero _
 ·intro k hk
  rw[e1]
  by_cases h:k=1
  ·subst k;rw[h0];simp only[coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
  ·exact (pow_dvd_pow t (show 2≤ k-0 by omega)).trans (th k)
 ·intro u ut h du
  have z:(D.F.coeff 1).coeff 0=D.gj 0:=by rw[e1,h0];simp only[coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
  rw[z] at h du
  apply isCoprime_self.mp
  rw[zcop]
  intro x
  left
  intro ux
  exact c.simple x (van_dvd ux ut) (van_dvd ux h) (van_dvd ux du)
end Charges
end
namespace Charges
variable {t:K[X]} (c:Charges D t)
include c
theorem germ (W:K[X]):t^2∣D.f1.eval W-D.gj 0:=by
 rw[h0,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_C,add_sub_cancel_right]
 exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow t (show 2≤4 by decide)).trans c.a) _)
  (dvd_mul_of_dvd_left c.b _)
theorem gd (W:K[X]):t^2∣(D.f1.eval W).derivative-(D.gj 0).derivative:=by
 rw[←derivative_sub]
 exact derivative_flat_dvd _ _ 1 (c.germ W)
theorem fg (W:K[X]):t∣D.f0.eval W-(Mi D 0+(D.gj 0).derivative*W):=by
 rw[Projective47.f0]
 simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X]
 rw[show ∀a b c d e f:K[X],a+b+c+d+e+f-(a+d)=b+c+e+f by intros;ring]
 exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left c.m1 _)
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) _))
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:2≠0)).trans c.bd) _))
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:4≠0)).trans c.ad) _)
theorem simple_cop {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0):
  IsCoprime R (D.gj 0).derivative:=by
 rw[zcop]
 intro x
 by_cases h:zmap x R=0
 ·exact Or.inr (c.simple x (van_dvd h rt) (van_dvd h rc))
 ·exact Or.inl h
theorem simple_h {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0) (W:K[X]):
  IsCoprime R (D.f1.eval W).derivative:=by
 rw[zcop]
 intro x
 by_cases h:zmap x R=0
 ·right
  have e:=van_dvd h (rt.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.gd W)))
  rw[map_sub] at e
  rw[sub_eq_zero.mp e]
  exact c.simple x (van_dvd h rt) (van_dvd h rc)
 ·exact Or.inl h
end Charges
namespace Charges
variable {t:K[X]} (c:Charges D t)
theorem hf (D:KerD45Data):D.f0.eval D.P=D.f1.eval D.P*D.P.derivative:=by
 rw[mul_comm]
 exact (eq_neg_of_add_eq_zero_left (at_real47 D)).trans (CharTwo.neg_eq _)
include c
theorem center {z:K} {A B:K[X][X]} {F:ContactPoly (Polynomial K)}
  (ae:A.map (evalRingHom z)=Mi D 0) (be:B.map (evalRingHom z)=(D.gj 0).derivative)
  (fe:evalZContact F z=D.F)
  {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0):
  Mandatory.Center R A B F z D.P:=by
 have he:R∣D.f1.eval D.P:=by
  exact (dvd_sub_left rc).mp (rt.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.germ D.P)))
 have hc:R∣Mi D 0-(D.gj 0).derivative*D.P:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  exact (dvd_sub_right (by rw[hf];exact dvd_mul_of_dvd_left he _:R∣D.f0.eval D.P)).mp
   (rt.trans (c.fg D.P))
 constructor
 ·rw[be];exact c.simple_cop rt rc
 ·rw[ae,be];exact hc
 ·rw[fe,←KerD45Data.f1];exact he
 ·rw[fe,←KerD45Data.f1];exact c.simple_h rt rc _
 ·rw[fe,←KerD45Data.f1,←KerD45Data.f0];exact hf D
end Charges
noncomputable def ca (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 0
noncomputable def cb (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 1
theorem coeff_cap (F:ContactPoly (Polynomial K)) (q j:ℕ):
  Mandatory.Cap ((F.coeff 0).coeff j) (mixed q F):=by
 intro i
 by_cases h:((F.coeff 0).coeff j).coeff i=0
 ·simp[h]
 exact (Nat.le_add_right _ _).trans ((mixed_le_iff q _ F).mp (le_refl _) 0 j i h)
theorem coords {z:K} (d:NativeAt g z (P z) (Az z)):
  (ca g.F).map (evalRingHom z)=Mi d.D 0 ∧
  (cb g.F).map (evalRingHom z)=(d.D.gj 0).derivative:=by
 have e (k:ℕ):((g.F.coeff 0).coeff k).map (evalRingHom z)=d.D.f0.coeff k:=by
  rw[KerD45Data.f0,d.contact]
  simp only[evalZContact,coeff_map,coe_mapRingHom]
 unfold ca cb
 rw[e,e,Projective47.f0]
 simp only[coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_mul_X]
 norm_num
theorem charges (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2)
  {z:K} (h:z∈u.V) (rt:IsCoprime (p.r z) v.t):
  Charges (x.d z (u.good z h).mem).D (normalize v.t):=by
 let hz:=(u.good z h).mem
 obtain ⟨m2,m1,A,B,pa,pb,_⟩:=u.joint_charge47 x h hq rt
 rw[x.m1 z hz] at m1
 rw[x.m2 z hz] at m2
 rw[x.a z hz] at pa
 rw[x.b z hz] at pb
 have n:normalize v.t∣v.t:=(normalize_associated _).dvd
 exact ⟨(pow_dvd_pow_of_dvd n 4).trans ⟨_,pa⟩,(pow_dvd_pow_of_dvd n 2).trans ⟨_,pb⟩,
  n.trans m1,(pow_dvd_pow_of_dvd n 3).trans m2,x.chart z hz,
  ⟨v.t,n,(normalize_associated _).symm.dvd,v.tn,u.joint_jet50 x h hq rt⟩⟩
section
open Family47.LinearJet.Pencil.Reduced.Equiv
section
theorem cp (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g):
  Span47.Param47 S 84 f.c:=
 (joint_param47 hq win 1 0 S).congr fun z hz=>by
  rw[x.c z hz]
  exact (joint_special47 (x.d z hz) 0).1.symm
def GCD (t h A:K[X]):Prop:=
 A∣t∧A∣h∧∀b:K[X],b∣t→b∣h→b∣A
theorem cohort (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
  {V:Finset K} (sub:V⊆S) (t:K[X]) (tn:t≠0) (large:t.natDegree*84< V.card):
  ∃U⊆V,V.card≤ U.card+t.natDegree*84∧∃A:K[X],A.Monic∧∀z∈U,GCD t (f.c z) A:=by
 have n (z:K) (h:z∈V):f.c z≠0:=fun e=>f.noRoot z (sub h) 0 1 one_ne_zero (by simp[e])
 obtain ⟨U,us,cc,A,an,at₁,gc⟩:=(cp x hq win).select_gcd sub n t tn large
 refine ⟨U,us,cc,normalize A,monic_normalize an,?_⟩
 intro z hz
 obtain ⟨ca,l⟩:=gc z hz
 exact ⟨normalize_dvd_iff.mpr at₁,normalize_dvd_iff.mpr ca,
  fun b bt bc=>dvd_normalize_iff.mpr (l b bt bc)⟩
namespace GCD
variable {t h A:K[X]} (f0:GCD t h A)
include f0
theorem dual {R:K[X]} (th:t∣R-h):GCD t R A:=by
 refine ⟨f0.1,(dvd_sub_left f0.2.1).mp (f0.1.trans th),?_⟩
 exact fun b bt br=>f0.2.2 b bt ((dvd_sub_right br).mp (bt.trans th))
theorem vanish (x:L₀) (tx:zmap x t=0) (hx:zmap x h=0):zmap x A=0:=by
 have a:EuclideanDomain.gcd t h∣A:=f0.2.2 _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
 have e:EuclideanDomain.gcd t h=t*EuclideanDomain.gcdA t h+h*EuclideanDomain.gcdB t h:=
  EuclideanDomain.gcd_eq_gcd_ab _ _
 apply van_dvd _ a
 rw[e,map_add,map_mul,map_mul,tx,hx,zero_mul,zero_mul,zero_add]
theorem split (unit:IsCoprime A h.derivative):
  ∃L:K[X],h=A*L∧IsCoprime t L:=by
 obtain ⟨L,eq⟩:=f0.2.1
 refine ⟨L,eq,(zcop _ _).mpr ?_⟩
 intro x
 by_contra! h
 have a:=f0.vanish x h.1 (by rw[eq,map_mul,h.2,mul_zero])
 have b:=((zcop _ _).mp unit x).resolve_left (not_not.mpr a)
 apply b
 rw[eq,derivative_mul,map_add,map_mul,map_mul,h.2,a,mul_zero,zero_mul,zero_add]
end GCD
end
section
def sites (g:Model u₀ u₁ q) (t:K[X]):=
 Finset.univ.filter fun i:I=> g.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
theorem at_sites {z:K} (d:NativeAt g z (P z) (Az z)) {t:K[X]} (c:Charges d.D t)
  (i:I) (hi:i∈sites g t) (T:Finset K) (sz:6≤ T.card):
  i∈Az z∧X-C (BinaryIRSProfile.domain i)∣d.D.gj 0:=by
 obtain ⟨_,hk,ti⟩:=Finset.mem_filter.mp hi
 refine ⟨joint_force47 d i hk ti ((pow_dvd_pow t (show 2≤4 by decide)).trans c.a)
  c.b ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) c.m1 T sz,?_⟩
 have hit:=Fibre47.receiver d.D i (by rw[d.orders,hk])
 have e:(liftH d.D (C (d.D.y i)) 1).eval (BinaryIRSProfile.domain i)=0:=by
  rw[hOne,Fibre47.evalbi,eval_C];exact hit.2
 have tdiv:X-C (BinaryIRSProfile.domain i)∣t:=dvd_iff_isRoot.mpr ti
 have h:=tdiv.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.germ (C (d.D.y i))))
 rw[hOne] at e
 exact (dvd_sub_right (dvd_iff_isRoot.mpr e)).mp h
theorem et {t A:K[X]} {z:K} (d:NativeAt g z (P z) (Az z)) (c:Charges d.D t)
  (ga:GCD t (d.D.gj 0) A) (am:A.Monic) (T:Finset K) (sz:6≤ T.card):
  ∃R:K[X],A=R*loc (sites g t)∧R.Monic∧IsCoprime R (loc (sites g t)):=by
 let E:=loc (sites g t)
 have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have ea:E∣A:=by
  rw[←pow_one E]
  apply loc_dvd_pow
  intro i hi
  rw[pow_one]
  exact ga.2.2 _ (dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2) (at_sites d c i hi T sz).2
 obtain ⟨R,hr⟩:=ea
 have eq:A=R*E:=hr.trans (mul_comm _ _)
 have rm:R.Monic:=by
  have e:=(show leadingCoeff A=1 from am)
  rw[eq,leadingCoeff_mul,em.leadingCoeff,mul_one] at e
  exact e
 refine ⟨R,eq,rm,(zcop R E).mpr ?_⟩
 intro x
 by_contra! h
 have ax:zmap x A=0:=by rw[eq,map_mul,h.1,zero_mul]
 have nz:=c.simple x (van_dvd ax ga.1) (van_dvd ax ga.2.1)
 obtain ⟨L,hl⟩:=ga.2.1
 apply nz
 rw[hl,derivative_mul,map_add,map_mul,map_mul,ax,zero_mul,add_zero,eq,derivative_mul,
  map_add,map_mul,map_mul,h.1,h.2,zero_mul,mul_zero,zero_add,zero_mul]
theorem free_sites {z:K} (d:NativeAt g z (P z) (Az z)) {t:K[X]} (c:Charges d.D t)
  (i:I) (hk:g.k i≠0) (hi:i∉sites g t) (T:Finset K) (sz:6≤ T.card):
  IsCoprime (X-C (BinaryIRSProfile.domain i)) t:=by
 apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
 rw[dvd_iff_isRoot]
 intro hx
 have hi1:g.k i≠1:=fun e=>hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,hx⟩)
 exact Fibre47.thole d.D i (by rw[d.orders];omega) _ c.m1 c.m2 c.a c.b
  (Fibre47.witness d i T sz) hx
