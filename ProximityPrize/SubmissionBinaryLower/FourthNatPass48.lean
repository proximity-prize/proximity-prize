import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeCore50
set_option linter.all false

set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
open Motion48
theorem duoLift50 (A:Finset I) (y:I→ K):
  ∃Yu:K[X],Yu.derivative=0∧∀i∈A,Yu.eval (BinaryIRSProfile.domain i)=y i:=by
 have sq:Function.Surjective (fun z:K=>z^2):=by
  apply Finite.surjective_of_injective
  intro x z eq
  change x^2=z^2 at eq
  apply sub_eq_zero.mp
  refine eq_zero_of_pow_eq_zero (n:=2) ?_
  linear_combination eq+(z^2-x*z)*CharTwo.two_eq_zero (R:=K)
 choose h he using fun i=>sq (y i)
 let Yu:=Lagrange.interpolate A BinaryIRSProfile.domain h
 refine ⟨Yu^2,derivative_square _,?_⟩
 intro i hi
 have v:Yu.eval (BinaryIRSProfile.domain i)=h i:=
  Lagrange.eval_interpolate_at_node h BinaryIRSProfile.domain.injective.injOn hi
 rw[eval_pow,v];exact he i
theorem duoLabel50 (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t) (sz:7≤ V.card)
  (a₀:K):
  let M:=loc (sites g (normalize v.t))
  ∃Yu W:K[X],Yu.derivative=0∧IsCoprime v.t W ∧
  ∀z∈V,∃G:K[X],u.shift47 a₀ z=(C (a₀^q)+C (z^q))*W+v.t*(p.r z*Yu+M*G):=by
 let A:=sites g (normalize v.t)
 obtain ⟨Yu₀,d₀,h₀⟩:=duoLift50 A u₀
 obtain ⟨Yu₁,d₁,h₁⟩:=duoLift50 A u₁
 let Yu:=Yu₀+C (a₀^q)*Yu₁
 let W:=v.V+v.t*(p.r a₀*Yu₁+p.r₁*Yu)
 refine ⟨Yu,W,by simp only[Yu,map_add,derivative_mul,derivative_C,d₀,d₁,mul_zero,zero_mul,zero_add],v.cop.add_mul_left_right _,?_⟩
 intro z hz
 let d:=x.d z (u.good z (sub hz)).mem
 have fit:loc A∣w.P z-(Yu₀+C (z^q)*Yu₁):=by
  rw[←pow_one (loc A)]
  apply loc_dvd_pow
  intro i hi
  have H:=(at_sites d (charges u x hq (sub hz) (rt z hz)) i hi V (by omega)).1
  rw[←d.fitSet,d.fullFits] at H
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_add,eval_mul,eval_C,h₀ _ hi,h₁ _ hi,x.msg _ (u.good z (sub hz)).mem]
  exact sub_eq_zero.mpr (H.trans (d.received i))
 obtain ⟨Q,eq⟩:=fit
 refine ⟨p.r a₀*Q,?_⟩
 change u.shift47 a₀ z=_+v.t*(p.r z*Yu+loc A*(p.r a₀*Q))
 rw[LinearJet.Pencil.Reduced.Equiv.shift47,sub_eq_iff_eq_add.mp eq]
 have r:p.r z=p.r a₀+(C (a₀^q)+C (z^q))*p.r₁:=by
  unfold LinearJet.Pencil.r LinearJet.x
  linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X])
 rw[r]
 unfold W Yu LinearJet.Pencil.Reduced.Equiv.denom LinearJet.Pencil.Reduced.u LinearJet.x
 linear_combination -(C (a₀^q)+C (z^q))*p.r₁*v.t*(Yu₀+C (a₀^q)*Yu₁)*CharTwo.two_eq_zero (R:=K[X]) -
  C (a₀^q)*p.r a₀*v.t*Yu₁*CharTwo.two_eq_zero (R:=K[X])
end T47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Motion48 AbForce48
theorem duoJet50 (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t)
  {V:Finset K} (sub:V⊆u.V) (rtV:∀z∈V,IsCoprime (p.r z) v.t) (sz:7≤ V.card)
  (th:loc (sites g (normalize v.t))∣v.t)
  (xc:loc (sites g (normalize v.t))∣(x.d a₀ (u.good a₀ h₀).mem).D.gj 0)
  (m₀:p.r₀.derivative=0) (m₁:p.r₁.derivative=0):
  ∃ node:Node50 (x.d a₀ (u.good a₀ h₀).mem).D v.t (loc (sites g (normalize v.t))),node.L0=0:=by
 let d:=x.d a₀ (u.good a₀ h₀).mem
 let h:=loc (sites g (normalize v.t))
 obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.joint_jet50 x h₀ hq rt
 have gg:=(charges u x hq h₀ rt).simple_cop (th.trans (normalize_associated _).symm.dvd) xc
 have div (a:K[X]) (da:v.t^2∣(v.t*H*a).derivative):h∣a:=by
  have d:=th.trans (jet_deriv50 v.tn cH da dc)
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right xc a.derivative)).mp d)
 have xa:=div A da
 have xb:=div B db
 have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)
 have tr₀ (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t∣v.t.derivative*Q:=by
  have dr:=(dvd_mul_right v.t h).trans (tr Q k q)
  rw[derivative_mul] at dr
  exact (dvd_add_left (dvd_mul_right _ _)).mp dr
 obtain ⟨yu,W,d₀,cW,lab⟩:=T47.duoLabel50 u x hq sub rtV sz a₀
 let a:Fin 7 ↪ ↥V:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.shift47 a₀ (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.joint_comp47 a₀ hq rt (a:=z l) (b:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
 let R:=p.r a₀
 have WC:IsCoprime v.t (R*W):=rt.symm.mul_right cW
 have graph (k:Fin 7):v.t^6*h∣liftC d.D (m k) (n k*v.t):=by
  rw[←x.cform p a₀ (u.good a₀ h₀).mem (m k) (n k*v.t)]
  unfold m n z
  change v.t^6*h∣p.con w a₀ (u.shift47 a₀ (a k).val) (u.denom (a k).val)
  rw[u.shift_contact47 x h₀ (sub (a k).property)]
  exact dvd_zero _
 have ok (k:Fin 7):=T47.lossShift50 d.D v.t R W p.r₁ A B M E yu h m n k ea eb pm pe v.tn
  (graph k) xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
  (tr₀ _ xc dc) (tr₀ _ xa da) (tr₀ _ xb db)
  (lab _ (a k).property).choose (C (a₀^q)+C ((z k)^q))
  (by simp only[map_add,derivative_C,zero_add]) (lab _ (a k).property).choose_spec
  (by unfold n R Pencil.r LinearJet.x;linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [←mul_assoc,←pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*yu:=by
  apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[←mul_assoc];exact sols 0
 have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
  rw[←add_comm (R.derivative*p.r₁),←derivative_mul,derivative_twice_zero]
 refine ⟨⟨A,B,M,E,R*W,_,yu,ea,eb,pm,pe,WC,ld,d₀,
  sols 5,sols 3,sols 1,zero,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩,?_⟩
 change R*p.r₁.derivative+R.derivative*p.r₁=0
 simp only[R,Pencil.r,LinearJet.x,map_add,derivative_mul,m₀,m₁,derivative_C,zero_mul,mul_zero,zero_add]
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Family47 Projective47 Pole48 Pole48.Fixed
namespace Motion48
noncomputable section
section
set_option maxHeartbeats 1100000
variable {t:K[X]}
theorem dupSq50 {W:Finset I} {P:K[X]} (fl:P.derivative=0) (dv:loc W∣P):
  loc W^2∣P:=by
 apply loc_dvd_pow
 intro i hi
 obtain ⟨Q,hq⟩:=(loc_factor i W hi).trans dv
 rw[hq,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul] at fl
 rw[hq,pow_two]
 exact mul_dvd_mul (dvd_refl _) ⟨-Q.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left fl⟩
theorem dupSqLift50 {W:Finset I} {P ZZ:K[X]} (fl:P.derivative=0) (zd:ZZ.derivative=0) (nz:ZZ≠0)
  (dv:ZZ*loc W∣P):ZZ*loc W^2∣P:=by
 obtain ⟨Q,hq⟩:=(dvd_mul_right _ _).trans dv
 rw[hq,derivative_mul,zd,zero_mul,zero_add] at fl
 rw[hq] at dv ⊢
 exact mul_dvd_mul (dvd_refl _) (dupSq50 ((mul_eq_zero.mp fl).resolve_left nz)
  ((mul_dvd_mul_iff_left nz).mp dv))
structure DuoPoleJet50 (D:KerD45Data) (t E:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 ρ:K[X]
 y:K[X]
 cop:IsCoprime t C₀
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*C₀
 l:E^2∣Mi D 0-ρ*y*C₀
 m:t^2*E^2∣Mi D 1-t^2*(ρ*y*B)
 n:t^4*E^2∣Mi D 2-t^4*(ρ*y*A)
 da:t*E^2∣(g*A).derivative-ρ*A
 db:t*E^2∣(g*B).derivative-ρ*B
 dc:t*E^2∣(g*C₀).derivative-ρ*C₀
theorem duo_reduce50 {U:Finset I} (tn:t≠0) (jet:Node50 D t (loc U)) (ln:jet.L0=0) (et:loc U∣t)
  (simple:∀x:L₀,zmap x t=0→zmap x (D.gj 0)=0→zmap x (D.gj 0).derivative≠0):
  Nonempty (DuoPoleJet50 D t (loc U)):=by
 obtain ⟨A,B,m,n,H,W,y,ha,hb,hm,hn,cp,_,yd,da,db,dc,pl,pm,pn,pk⟩:=jet
 change W=0 at ln
 have cop:=cp.mul_left (cp.of_isCoprime_of_dvd_left et)
 rw[ln,zero_mul,add_zero] at pm pn
 replace pm:=cop.dvd_of_dvd_mul_left pm
 replace pn:=cop.dvd_of_dvd_mul_left pn
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gc:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have gg:IsCoprime g (D.gj 0).derivative:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x g=0
  ·have van {p:K[X]} (d:g∣p):zmap x p=0:=by obtain ⟨u,rfl⟩:=d;rw[map_mul,h,zero_mul]
   exact .inr (simple x (van gt) (van gc))
  exact .inl h
 have div (a:K[X]) (da:t^2*loc U∣(t*H*a).derivative):g∣a:=by
  have d:=gt.trans (AbForce48.jet_deriv50 tn cp ((dvd_mul_right _ _).trans da) ((dvd_mul_right _ _).trans dc))
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right gc a.derivative)).mp d)
 obtain ⟨a,rfl⟩:=div A da
 obtain ⟨b,rfl⟩:=div B db
 obtain ⟨c,hc⟩:=gc
 have cg:IsCoprime t c:=by
  apply (zcop _ _).mpr
  intro x
  by_contra! h
  have cn:zmap x (D.gj 0)=0:=by rw[hc,map_mul,h.2,mul_zero]
  have gn:zmap x g=0:=by
   unfold g
   rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,h.1,cn]
   ring
  apply simple x h.1 cn
  rw[hc,derivative_mul,map_add,map_mul,map_mul,h.2,gn]
  ring
 rw[hc] at dc pl
 have dh:t∣(t*H).derivative*g:=by
  apply cg.dvd_of_dvd_mul_right
  rw[mul_assoc]
  rw[derivative_mul] at dc
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
   ((dvd_pow_self _ (by decide:2≠0)).trans ((dvd_mul_right _ _).trans dc))
 obtain ⟨L,hl⟩:=dh
 obtain ⟨U₁,V,uv⟩:=cp.mul_left (show IsCoprime (loc U^2) H from (cp.of_isCoprime_of_dvd_left et).pow_left)
 have inv (p r:K[X]) (d:t*(loc U)^2∣H*p+r):t*(loc U)^2∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(loc U)^2*(U₁*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 let ρ:=-V*L
 have der (p:K[X]) (dp:t^2*loc U∣(t*H*(g*p)).derivative):t*loc U^2∣(g*p).derivative-ρ*p:=by
  replace dp:=dupSqLift50 (derivative_twice_zero _) (derivative_square _) (pow_ne_zero _ tn) dp
  rw[derivative_mul,←mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,←mul_add,mul_assoc t t] at dp
  unfold ρ;rw[mul_assoc (-V) L]
  exact inv _ _ ((mul_dvd_mul_iff_left tn).mp dp)
 have gen (i:Fin 3) (ZZ p:K[X]) (zd:ZZ.derivative=0) (nz:ZZ≠0)
   (hp:t*loc U^2∣(g*p).derivative-ρ*p)
   (di:ZZ*loc U∣Mi D i+ZZ*((g*p).derivative*y)):
   ZZ*loc U^2∣Mi D i-ZZ*(ρ*y*p):=by
  have d:derivative (Mi D i+ZZ*((g*p).derivative*y))=0:=by
   have m0:derivative (Mi D i)=0:=derivative_comp_square _
   have fd:derivative ((g*p).derivative*y)=0:=by rw[derivative_mul,derivative_twice_zero,yd];ring
   rw[map_add,m0,derivative_mul,zd,fd]
   ring
  have e:=dupSqLift50 d zd nz di
  have eo:loc U^2∣(g*p).derivative-ρ*p:=(dvd_mul_left _ _).trans hp
  convert dvd_sub e (mul_dvd_mul (dvd_refl ZZ) (dvd_mul_of_dvd_left eo y)) using 1
  linear_combination -ZZ*ρ*y*p*CharTwo.two_eq_zero (R:=K[X])
 refine ⟨⟨g,a,b,c,ρ,y,cg,ha,hb,hc,?_,?_,?_,der _ da,der _ db,der _ dc⟩⟩
 ·simpa only [one_mul] using gen 0 1 c derivative_one one_ne_zero (der _ dc)
   (by simpa only [one_mul] using pl)
 ·apply gen 1 (t^2) b (derivative_square _) (pow_ne_zero _ tn) (der _ db)
  rw[hm,pow_two,mul_assoc t t,mul_assoc t t,←mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pm)
 ·apply gen 2 (t^4) a (derivative_fourth _) (pow_ne_zero _ tn) (der _ da)
  rw[hn,show t^4=t^3*t by ring,mul_assoc (t^3) t,mul_assoc (t^3) t,←mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pn)
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
theorem duo_expand50 {E:K[X]} (p:DuoPoleJet50 D t E):
  ∃H,Duo50 t E D.f0 D.f1 H:=by
 obtain ⟨α₀,hα₀⟩:=p.l
 obtain ⟨α₂,hα₂⟩:=p.m
 obtain ⟨α₄,hα₄⟩:=p.n
 obtain ⟨α₅,hα₅⟩:=p.da
 obtain ⟨α₃,hα₃⟩:=p.db
 obtain ⟨α₁,hα₁⟩:=p.dc
 let H:BiPoly K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.C₀
 let A:BiPoly K:=C α₀+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5
 let W:BiPoly K:=C p.ρ*X^1+C (p.ρ*p.y)
 refine ⟨H,?_,?_,?_,⟨p.g,A,W,?_,?_,?_,?_,?_,?_⟩⟩
 ·unfold H
  exact taper_sum50 (taper_sum50 (taper_mono50 (dvd_mul_right _ _)) (taper_mono50 (dvd_mul_right _ _))) (tap_const50 _ _)
 ·unfold H
  exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (deg_mono50 _ _ (by decide)))) (by simp))
 ·simpa [H,coeff_add,coeff_C_mul_X_pow] using p.cop
 ·rw[h0,p.a,p.b,p.c]
  unfold H
  simp only[map_mul]
  ring
 ·rw[Projective47.f0,p.c,p.b,p.a,sub_eq_iff_eq_add.mp hα₀,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,derivative_square,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,derivative_fourth,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
   sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  ring
 ·exact taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (tap_const50 α₀ t) (taper_gen50 t 1 α₁)) (taper_gen50 t 2 α₂)) (taper_gen50 t 3 α₃)) (taper_gen50 t 4 α₄)) (taper_gen50 t 5 α₅)
 ·have plus {u v:BiPoly K}:u.natDegree≤5→v.natDegree≤5→(u+v).natDegree≤5:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact plus (plus (plus (plus (plus (show (C α₀:BiPoly K).natDegree≤5 by simp) (deg_mono50 5 (t^1*α₁) (i:=1) (by decide))) (deg_mono50 5 (t^2*α₂) (i:=2) (by decide))) (deg_mono50 5 (t^3*α₃) (i:=3) (by decide))) (deg_mono50 5 (t^4*α₄) (i:=4) (by decide))) (deg_mono50 5 (t^5*α₅) (i:=5) (by decide))
 ·apply Taper.small
  unfold W
  exact (natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (by rw[natDegree_C];decide))
 ·unfold W
  exact (natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (by rw[natDegree_C];decide))
theorem duo_down50 {E:K[X]} {F G H:BiPoly K} (h:Duo50 t E F G H) {u:K[X]} (ut:u∣t):Duo50 u E F G H:=by
 have act {q:ℕ} {A:BiPoly K} (v:Taper t A q):Taper u A q:=fun k=>(pow_dvd_pow_of_dvd ut _).trans (v k)
 obtain ⟨g,A,Z₀,hm,fm,at₀,ad,zt,zd⟩:=h.lift
 exact ⟨act h.td,h.hd,h.cop.of_isCoprime_of_dvd_left ut,⟨g,A,Z₀,hm,fm,act at₀,ad,act zt,zd⟩⟩
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Family47.LinearJet.Pencil.Reduced.Equiv
section
theorem data {V:Finset K} (sz:6≤ V.card) (t:K[X]) (tm:t.Monic)
  (d:∀z∈V,NativeAt g z (P z) (Az z))
  (ch:∀z h,Charges (d z h).D t) (A:K[X]) (am:A.Monic) (ga:∀z h,GCD t ((d z h).D.gj 0) A)
  (tight:Bool) (duo:tight=true→∀z hz,loc (sites g t)∣t→loc (sites g t)∣(d z hz).D.gj 0 →
    Fixed.DuoIn50 t (loc (sites g t)) (d z hz).D.F):
  ∃p:B6430StrongFourthGates.Motion48.Data g (sites g t) V P t,
   p.E.natDegree=(sites g t).card∧p.D.natDegree+p.E.natDegree≤ t.natDegree∧p.tight=tight:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< V.card by omega)
 obtain ⟨R,eq,rm,cop⟩:=et (d z hz) (ch z hz) (ga z hz) am V sz
 let E:=loc (sites g t)
 have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have ea:E∣A:=⟨R,eq.trans (mul_comm _ _)⟩
 have ra:R∣A:=⟨E,eq⟩
 have at₁:A∣t:=(ga z hz).1
 have ce (B:K[X]) (ba:B∣A) (y:K) (hy:y∈V):
   Mandatory.Center B (ca g.F) (cb g.F) g.F y (P y):=by
  obtain ⟨e0,e1⟩:=coords (d y hy)
  rw[←(d y hy).message]
  exact (ch y hy).center e0 e1 (d y hy).contact.symm (ba.trans at₁) (ba.trans (ga y hy).2.1)
 have bd:R.natDegree+E.natDegree≤ t.natDegree:=by
  have:=natDegree_le_of_dvd at₁ tm.ne_zero
  rwa [eq,natDegree_mul rm.ne_zero em.ne_zero] at this
 refine ⟨⟨R,E,ca g.F,cb g.F,rm,em,tm,ea.trans at₁,cop,coeff_cap g.F q 0,coeff_cap g.F q 1,
  ?_,ce R ra,ce E ea,?_,?_,fun i hi=>loc_factor i (sites g t) hi,?_,tight,?_,
  fun i hk hi=>free_sites (d z hz) (ch z hz) i hk hi V sz⟩,?_,?_,rfl⟩
 ·intro y hy
  rw[←(d y hy).contact]
  exact (ch y hy).shape
 ·intro y hy
  let D:=(d y hy).D
  have gd:GCD t (D.f1.eval D.P) A:=(ga y hy).dual
   ((dvd_pow_self _ (by decide:2≠0)).trans ((ch y hy).germ D.P))
  rw[←(d y hy).message,←(d y hy).contact,←KerD45Data.f1]
  change ∃L:K[X],D.f1.eval D.P=R*E*L∧IsCoprime t L
  rw[show R*E=A from eq.symm]
  exact gd.split ((ch y hy).simple_h at₁ (ga y hy).2.1 _)
 ·intro y hy
  rw[←(d y hy).message,←(d y hy).contact,←KerD45Data.f1]
  exact (d y hy).D.f1_eval_P_ne_zero
 ·intro i hi y hy
  have h:=(at_sites (d y hy) (ch y hy) i hi V sz).1
  rw[←(d y hy).fitSet,(d y hy).fullFits] at h
  rw[←(d y hy).message,B6407HybridP64.eval_linePow]
  exact h.trans ((d y hy).received i)
 ·intro tr y hy
  rw[←(d y hy).contact]
  exact duo tr y hy (ea.trans at₁) (ea.trans (ga y hy).2.1)
 ·dsimp only
  exact loc_deg (sites g t)
 ·dsimp only
  exact bd
end
section
theorem batch (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t)
  (td:v.t.natDegree≤4200) (large:100001000000≤ V.card):
  ∃U⊆V,V.card≤ U.card+352800 ∧
   ∀W⊆U,6≤ W.card → ∃z:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) W P (normalize v.t),
   z.E.natDegree=(sites g (normalize v.t)).card∧z.D.natDegree+z.E.natDegree≤(normalize v.t).natDegree ∧
    (p.r₀.derivative=0→p.r₁.derivative=0→z.tight=true):=by
 let t:=normalize v.t
 have tm:t.Monic:=monic_normalize v.tn
 have tn:t.natDegree≤4200:=by rwa [show t=normalize v.t from rfl,natDegree_normalize]
 have subS:V⊆S:=fun z h=>(u.good z (sub h)).mem
 obtain ⟨U,us,b,A,am,gc⟩:=cohort x hq win subS t tm.ne_zero (by omega)
 refine ⟨U,us,by omega,?_⟩
 intro W ws sz
 let tight:=decide (p.r₀.derivative=0∧p.r₁.derivative=0)
 have gd (z:K) (hz:z∈W):GCD t ((x.d z (subS (us (ws hz)))).D.gj 0) A:=by
  rw[←x.c z (subS (us (ws hz)))]
  exact gc z (ws hz)
 have duo (tr:tight=true) (y:K) (hy:y∈W)
   (th:loc (sites g t)∣t) (ec:loc (sites g t)∣(x.d y (subS (us (ws hy)))).D.gj 0):
   Fixed.DuoIn50 t (loc (sites g t)) (x.d y (subS (us (ws hy)))).D.F:=by
  obtain ⟨d₀,d₁⟩:=of_decide_eq_true tr
  have dt:=(normalize_associated v.t).dvd
  have e:=th.trans dt
  have ht:=us (ws hy)
  obtain ⟨N,ln⟩:=u.duoJet50 x (sub ht) hq (rt y ht) sub rt (by omega) e ec d₀ d₁
  have c:=(charges u x hq (sub ht) (rt y ht)).simple
  have sp:∀a:L₀,zmap a v.t=0→zmap a ((x.d y (subS ht)).D.gj 0)=0 →
    zmap a ((x.d y (subS ht)).D.gj 0).derivative≠0:=by
   intro a ha
   exact c a (van_dvd ha (normalize_associated v.t).symm.dvd)
  obtain ⟨r⟩:=duo_reduce50 v.tn N ln e sp
  obtain ⟨H,jh⟩:=duo_expand50 r
  rw[KerD45Data.f0,KerD45Data.f1] at jh
  exact ⟨H,duo_down50 jh dt⟩
 obtain ⟨z,a,b,zt⟩:=data sz t tm (fun y h=>x.d y (subS (us (ws h))))
  (fun z hz=>charges u x hq (sub (us (ws hz))) (rt z (us (ws hz)))) A am gd tight duo
 exact ⟨z,a,b,fun h k=>zt.trans (decide_eq_true ⟨h,k⟩)⟩
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
open Family47.LinearJet.Pencil.Reduced.Equiv Family47.S47
structure Shift (D R:KerD45Data) (r t c b J j:K[X]):Prop where
 rn:r≠0
 dr:r.derivative=0
 tn:t≠0
 cn:c≠0
 rt:IsCoprime r t
 rc:IsCoprime r c
 rJ:IsCoprime r J
 rz:IsCoprime r R.ResY
 ra:IsCoprime r (R.gj 2)
 ct:ChartNative47 D
 h: ∀W:K[X],J*liftH D (W+b) c=j*liftH R W (r*t)
 f: ∀W:K[X],J*(r*t*c)*liftF D (W+b) c=j*(r*t*c)*liftF R W (r*t)+
   j*liftH R W (r*t)*(error47 (r*t) b c).eval W
namespace Shift
variable {R:KerD45Data} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
def eps (t c b:K[X]) (Y₁:K[X][X]):=
 C (t.derivative*c-t*c.derivative)*Y₁-C (t*(b.derivative*c+b*c.derivative))
def hstar (R:KerD45Data) (t:K[X]) (B:K[X][X]):=(sc R.f1 t 4).comp B
def fstar (R:KerD45Data) (t:K[X]) (B:K[X][X]):=(sc R.f0 t 5).comp B
theorem hscale (D:KerD45Data) (r B t:K[X]):
  liftH D (r*B) (r*t)=r^4*liftH D B t:=by unfold liftH;ring
theorem fscale (D:KerD45Data) (r B t:K[X]):
  liftF D (r*B) (r*t)=r^5*liftF D B t:=by unfold liftF;ring
theorem hstar_eval (R:KerD45Data) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (hstar R t B).eval x=liftH R (B.eval x) t:=by rw[hstar,eval_comp,hval _ tn]
theorem fstar_eval (R:KerD45Data) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (fstar R t B).eval x=liftF R (B.eval x) t:=by rw[fstar,eval_comp,fval _ tn]
include s
theorem herr (w:K[X]):J*c^4*D.f1.eval w=j*liftH R (c*w-b) (r*t):=by
 have E:=s.h (c*w-b)
 rw[sub_add_cancel,show liftH D (c*w) c=c^4*D.f1.eval w by
  rw[←hOne,←hscale,mul_one],←mul_assoc] at E
 exact E
theorem ferr (w:K[X]):
  J*t*c^6*D.f0.eval w=j*(t*c*liftF R (c*w-b) (r*t)+liftH R (c*w-b) (r*t)*
  ((t.derivative*c-t*c.derivative)*(c*w-b)-t*(b.derivative*c+b*c.derivative))):=by
 have E:=s.f (c*w-b)
 rw[sub_add_cancel,show liftF D (c*w) c=c^5*D.f0.eval w by
  rw[←fOne,←fscale,mul_one]] at E
 have et (W:K[X]):(error47 (r*t) b c).eval W=r*((t.derivative*c-t*c.derivative)*W-
   t*(b.derivative*c+b*c.derivative)):=by
  simp only[error47,eval_add,eval_sub,eval_mul,eval_C,eval_X,derivative_mul,s.dr]
  ring
 rw[et] at E
 apply mul_left_cancel₀ s.rn
 linear_combination E
theorem hbase:C (J*c^4)*D.f1=C j*hstar R (r*t) (C c*X-C b):=by
 apply Polynomial.funext
 intro W
 rw[eval_mul,eval_C,eval_mul,eval_C,hstar_eval _ (mul_ne_zero s.rn s.tn),eval_sub,
  eval_mul,eval_C,eval_X,eval_C,s.herr]
theorem fbase:C (J*t*c^6)*D.f0=C j*(C (t*c)*fstar R (r*t) (C c*X-C b)+
  hstar R (r*t) (C c*X-C b)*eps t c b (C c*X-C b)):=by
 apply Polynomial.funext
 intro W
 simp only[eps,eval_mul,eval_C,eval_add,eval_sub,eval_X,
  hstar_eval _ (mul_ne_zero s.rn s.tn),fstar_eval _ (mul_ne_zero s.rn s.tn)]
 exact s.ferr W
end Shift
end
namespace Shift
variable {R:KerD45Data} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
section
include s
theorem jcop:IsCoprime r j:=by
 apply (zcop _ _).mpr
 intro x
 by_contra! h
 have u {V:K[X]} (a:IsCoprime r V):=((zcop _ _).mp a x).resolve_left (not_not.mpr h.1)
 have he:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.hbase
 have fe:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.fbase
 have uz {L:K[X]} (n:IsCoprime r L):(C (zmap x L):L₀[X])≠0:=C_ne_zero.mpr (u n)
 simp only[Polynomial.map_mul,map_C,h.2,C_0,zero_mul] at fe he
 exact (Projective47.nat_prim s.ct x).elim
  (fun p=>p ((mul_eq_zero.mp fe).resolve_left (uz ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right))))
  (fun p=>p ((mul_eq_zero.mp he).resolve_left (uz (s.rJ.mul_right s.rc.pow_right))))
theorem fit_mu: ∃μ V:K[X],c*μ-b=r*V:=by
 obtain ⟨a,k,h⟩:=s.rc
 exact ⟨k*b,-a*b,by linear_combination b*h⟩
theorem fit_eps: ∃L W:K[X],-(b.derivative*c+b*c.derivative)-c^2*L=r*W:=by
 obtain ⟨a,k,h⟩:=show IsCoprime r (c^2) from s.rc.pow_right
 let e:=b.derivative*c+b*c.derivative
 refine ⟨-k*e,-a*e,?_⟩
 change -e-c^2*(-k*e)=r*(-a*e)
 linear_combination e*h
end
section
include s
theorem carry_h {μ V:K[X]} (vm:c*μ-b=r*V):
  C (J*c^4)*pull μ r D.f1=C (r^4)*(C j*hstar R t (C c*X+C V)):=by
 apply Polynomial.funext
 intro W
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval]
 rw[s.herr,hstar_eval _ s.tn,eval_add,eval_mul,eval_C,eval_X,eval_C,
  show c*(r*W+μ)-b=r*(c*W+V) by linear_combination vm,hscale]
 ring
theorem carry_f {μ V L M:K[X]} (vm:c*μ-b=r*V)
  (lm:-(b.derivative*c+b*c.derivative)-c^2*L=r*M):
  C (J*t*c^6)*(pull μ r D.f0-C L*pull μ r D.f1)=
  C (r^5)*(C j*(C (t*c)*fstar R t (C c*X+C V)+
  hstar R t (C c*X+C V)*(C (t.derivative*c-t*c.derivative)*(C c*X+C V)+C (t*M)))):=by
 apply Polynomial.funext
 intro W
 let B:=c*W+V
 let Y₁:=r*W+μ
 have E:c*Y₁-b=r*B:=by unfold Y₁ B;linear_combination vm
 have fe:=s.ferr Y₁
 have he:=s.herr Y₁
 rw[E,hscale,fscale] at fe
 rw[E,hscale] at he
 have ce:(t.derivative*c-t*c.derivative)*(r*B)-t*(b.derivative*c+b*c.derivative)=
   r*((t.derivative*c-t*c.derivative)*B+t*M)+t*c^2*L:=by linear_combination t*lm
 rw[ce] at fe
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval,
  hstar_eval _ s.tn,fstar_eval _ s.tn,eval_sub]
 change J*t*c^6*(D.f0.eval Y₁-L*D.f1.eval Y₁)=
   r^5*(j*(t*c*liftF R B t+liftH R B t*((t.derivative*c-t*c.derivative)*B+t*M)))
 linear_combination fe-(L*t*c^2)*he
end
section
include s
theorem carry {μ V:K[X]} (vm:c*μ-b=r*V):
  ∃H K₀ L:K[X][X],pull μ r D.f1=C r^4*H∧pull μ r D.f0=C r^4*(C r*K₀+H*L):=by
 obtain ⟨A,M,lm⟩:=s.fit_eps
 have req (l:ℕ) (u:K[X]) (cp:IsCoprime r u) (P Q:K[X][X])
   (eq:C u*P=C (r^l)*Q):C r^l∣P:=
  ((cp.map C).pow_left).dvd_of_dvd_mul_left (by rw[eq,map_pow];exact dvd_mul_right _ _)
 obtain ⟨H,he⟩:=req 4 _ (s.rJ.mul_right s.rc.pow_right) _ _ (s.carry_h vm)
 obtain ⟨K₀,ke⟩:=req 5 _ ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right)
  _ _ (s.carry_f vm lm)
 refine ⟨H,K₀,C A,he,?_⟩
 rw[he] at ke
 linear_combination ke
theorem leading {μ:K[X]} {H:K[X][X]} (he:pull μ r D.f1=C r^4*H):
  H.natDegree=4∧H.leadingCoeff=D.gj 2:=by
 have nd:(C r*(X:K[X][X])).natDegree=1:=natDegree_C_mul_X _ s.rn
 have hd:(pull μ r D.f1).natDegree=4:=by
  rw[pull,natDegree_comp,nd,natDegree_taylor,D.f1_natDegree_eq,mul_one]
 have rn:C r^4≠(0:K[X][X]):=pow_ne_zero _ (C_ne_zero.mpr s.rn)
 have hn:H≠0:=by
  intro h
  rw[he,h,mul_zero,natDegree_zero] at hd
  contradiction
 have lt:=congrArg (@Polynomial.leadingCoeff K[X] _) he
 rw[pull,leadingCoeff_comp (show (C r*(X:K[X][X])).natDegree≠0 by rw[nd];decide),leadingCoeff_C_mul_X,
  leadingCoeff_taylor,natDegree_taylor,D.f1_natDegree_eq,leadingCoeff_mul,
  leadingCoeff_pow,leadingCoeff_C] at lt
 rw[he,natDegree_mul rn hn,←map_pow,natDegree_C,zero_add] at hd
 refine ⟨hd,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 s.rn)
 have cc:D.f1.leadingCoeff=D.gj 2:=by
  unfold Polynomial.leadingCoeff
  rw[D.f1_natDegree_eq]
  exact D.f1_coeff_even 2
 rw[←lt,cc,mul_comm]
set_option maxHeartbeats 90000 in
theorem frame {A μ V:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime r (D.gj 2))
  (flat:(D.gj 2*A).derivative=0):
  Nonempty (Pole48.Frame r A μ D.F):=by
 obtain ⟨H,K₀,L,he,fe⟩:=s.carry vm
 obtain ⟨hd,hl⟩:=s.leading he
 have e1:D.F.coeff 1=D.f1:=by rw[KerD45Data.f1]
 have e0:D.F.coeff 0=D.f0:=by rw[KerD45Data.f0]
 have a:(D.F.coeff 1).coeff 4=D.gj 2:=by rw[e1];exact D.f1_coeff_even 2
 refine ⟨⟨H,K₀,L,s.rn,s.dr,by rw[e1];exact D.f1_natDegree_eq.le,
  by rw[e0];exact D.f0_natDegree_le,by rw[a];exact cp,by rw[a];exact flat,?_,by rw[hl];exact cp.symm,
  hd,?_,?_⟩⟩
 ·rw[a,e0,gj_derivative]
  exact D.f0_coeff_odd 2
 ·rw[e1]
  exact he
 ·rw[e0]
  exact fe
end
end Shift
section
open Family47.S47
theorem unramified (R:KerD45Data) {N T:K[X]} (x:L₀)
  (an:zmap x (R.gj 2)≠0) (rn:zmap x R.ResY≠0)
  (nt:zmap x N≠0∨zmap x T≠0) (ct:liftC R N T=0):
  zmap x (liftH R N T)≠0:=by
 intro zero
 by_cases tx:zmap x T=0
 ·have ne:=nt.resolve_right (not_not.mpr tx)
  apply mul_ne_zero an (pow_ne_zero 4 ne)
  simpa [liftH,tx] using zero
 have t0:T≠0:=fun e=>tx (by rw[e,map_zero])
 have fz:zmap x (liftF R N T)=0:=by
  unfold liftC at ct
  have e:=congrArg (zmap x) ct
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left tx
 rw[←fval _ t0,←eval_map_apply] at fz
 rw[←hval _ t0,←eval_map_apply] at zero
 have fd:(sc R.f0 T 5).natDegree≤5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.f0_natDegree_le
 have hd:(sc R.f1 T 4).natDegree≤4:=by
  rw[hsc,natDegree_scaleRoots,R.f1_natDegree_eq]
 have e:=P64Resultant.fixed_resultant_eq_zero_of_common_root
  (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
 rw[resultant_map_map] at e
 have h:=scaled R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
namespace Shift
variable {R:KerD45Data} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
include s
omit s in
theorem cscale (R:KerD45Data) (d n t:K[X]):
  liftC R (d*n) (d*t)=d^6*liftC R n t:=by
 rw[liftC,liftC,hscale,fscale,derivative_mul,derivative_mul]
 linear_combination d^5*n*t*liftH R n t*d.derivative*(CharTwo.two_eq_zero (R:=K[X]))
theorem hpass {N T:K[X]} (nt:IsCoprime N T) (ct:liftC R N (T*t)=0):
  IsCoprime r (liftH R N (T*t)):=by
 apply (zcop _ _).mpr
 intro x
 by_cases h:zmap x r=0
 ·have u {V:K[X]} (a:IsCoprime r V):=((zcop _ _).mp a x).resolve_left (not_not.mpr h)
  refine Or.inr (unramified R x (u s.ra) (u s.rz) ?_ ct)
  refine ((zcop _ _).mp nt x).imp_right ?_
  intro z
  rw[map_mul]
  exact mul_ne_zero z (u s.rt)
 exact Or.inl h
theorem journey {μ V n e d:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime n e)
  (re:r=d*e) (de:c*D.P-b=d*n) (ce:liftC R (c*D.P-b) (r*t)=0):
  d∣D.P-μ∧∃h:K[X],IsCoprime r h∧D.f1.eval D.P=d^4*h:=by
 have dn:d≠0:=left_ne_zero_of_mul (show d*e≠0 by rw[←re];exact s.rn)
 have strip {P:K[X]} (cq:IsCoprime r P):IsCoprime d P:=by rw[re] at cq;exact cq.of_mul_left_left
 have cop:=strip s.rc
 refine ⟨cop.dvd_of_dvd_mul_left ?_,?_⟩
 ·exact ⟨n-e*V,by linear_combination de-vm-V*re⟩
 rw[de,re,mul_assoc,cscale] at ce
 have cn:liftC R n (e*t)=0:=(mul_eq_zero.mp ce).resolve_left (pow_ne_zero _ dn)
 have E:=s.herr D.P
 rw[de,re,mul_assoc d e t,hscale] at E
 have dp:IsCoprime (d^4) (J*c^4):=strip (s.rJ.mul_right s.rc.pow_right) |>.pow_left
 obtain ⟨h,hh⟩:=dp.dvd_of_dvd_mul_left (by rw[E,mul_left_comm];exact dvd_mul_right _ _)
 rw[hh,mul_left_comm,mul_left_comm j] at E
 have val:=mul_left_cancel₀ (pow_ne_zero 4 dn) E
 have uv:=s.jcop.mul_right (s.hpass cp cn)
 rw[←val] at uv
 exact ⟨h,uv.of_mul_right_right,hh⟩
