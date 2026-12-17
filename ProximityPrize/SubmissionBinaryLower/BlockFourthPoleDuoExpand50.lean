import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeCore50
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
import ProximityPrize.SubmissionBinaryLower.BlockFourthPoleDuoCount50
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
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
    ∃Yu:K[X],Yu.derivative=0 ∧ ∀i∈A,Yu.eval (BinaryIRSProfile.domain i)=y i:=by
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
  rw [eval_pow,v];exact he i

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
  refine ⟨Yu,W,by simp only [Yu,map_add,derivative_mul,derivative_C,d₀,d₁,mul_zero,zero_mul,zero_add],v.cop.add_mul_left_right _,?_⟩
  intro z hz
  let d:=x.d z (u.good z (sub hz)).mem
  have fit:loc A∣w.P z-(Yu₀+C (z^q)*Yu₁):=by
    rw [←pow_one (loc A)]
    apply loc_dvd_pow
    intro i hi
    have H:=(at_sites d (charges u x hq (sub hz) (rt z hz)) i hi V (by omega)).1
    rw [←d.fitSet,d.fullFits] at H
    rw [pow_one]
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_sub,eval_add,eval_mul,eval_C,h₀ _ hi,h₁ _ hi,x.msg _ (u.good z (sub hz)).mem]
    exact sub_eq_zero.mpr (H.trans (d.received i))
  obtain ⟨Q,eq⟩:=fit
  refine ⟨p.r a₀*Q,?_⟩
  change u.shift47 a₀ z=_+v.t*(p.r z*Yu+loc A*(p.r a₀*Q))
  rw [LinearJet.Pencil.Reduced.Equiv.shift47,sub_eq_iff_eq_add.mp eq]
  have r:p.r z=p.r a₀+(C (a₀^q)+C (z^q))*p.r₁:=by
    unfold LinearJet.Pencil.r LinearJet.x
    linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X])
  rw [r]
  unfold W Yu LinearJet.Pencil.Reduced.Equiv.denom LinearJet.Pencil.Reduced.u LinearJet.x
  linear_combination -(C (a₀^q)+C (z^q))*p.r₁*v.t*(Yu₀+C (a₀^q)*Yu₁)*CharTwo.two_eq_zero (R:=K[X]) -
    C (a₀^q)*p.r a₀*v.t*Yu₁*CharTwo.two_eq_zero (R:=K[X])

end T47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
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
    rw [derivative_mul] at d
    exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right xc a.derivative)).mp d)
  have xa:=div A da
  have xb:=div B db
  have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
    rw [show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
    apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
    exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
      ((show v.t*h∣v.t^2 by rw [pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)

  have tr₀ (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t∣v.t.derivative*Q:=by
    have dr:=(dvd_mul_right v.t h).trans (tr Q k q)
    rw [derivative_mul] at dr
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
    rw [←x.cform p a₀ (u.good a₀ h₀).mem (m k) (n k*v.t)]
    unfold m n z
    change v.t^6*h∣p.con w a₀ (u.shift47 a₀ (a k).val) (u.denom (a k).val)
    rw [u.shift_contact47 x h₀ (sub (a k).property)]
    exact dvd_zero _
  have ok (k:Fin 7):=T47.lossShift50 d.D v.t R W p.r₁ A B M E yu h m n k ea eb pm pe v.tn
    (graph k) xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
    (tr₀ _ xc dc) (tr₀ _ xa da) (tr₀ _ xb db)
    (lab _ (a k).property).choose (C (a₀^q)+C ((z k)^q))
    (by simp only [map_add,derivative_C,zero_add]) (lab _ (a k).property).choose_spec
    (by unfold n R Pencil.r LinearJet.x;linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
  have sols:=T47.solve m n _ _ cop ok
  have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
    (mul_dvd_mul_iff_left v.tn).mp (by rwa [←mul_assoc,←pow_two])
  have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*yu:=by
    apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
    rw [←mul_assoc];exact sols 0
  have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
    rw [←add_comm (R.derivative*p.r₁),←derivative_mul,derivative_twice_zero]
  refine ⟨⟨A,B,M,E,R*W,_,yu,ea,eb,pm,pe,WC,ld,d₀,
    sols 5,sols 3,sols 1,zero,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩,?_⟩
  change R*p.r₁.derivative+R.derivative*p.r₁=0
  simp only [R,Pencil.r,LinearJet.x,map_add,derivative_mul,m₀,m₁,derivative_C,zero_mul,mul_zero,zero_add]

end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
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
  rw [hq,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul] at fl
  rw [hq,pow_two]
  exact mul_dvd_mul (dvd_refl _) ⟨-Q.derivative,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left fl⟩

theorem dupSqLift50 {W:Finset I} {P ZZ:K[X]} (fl:P.derivative=0) (zd:ZZ.derivative=0) (nz:ZZ≠0)
    (dv:ZZ*loc W∣P):ZZ*loc W^2∣P:=by
  obtain ⟨Q,hq⟩:=(dvd_mul_right _ _).trans dv
  rw [hq,derivative_mul,zd,zero_mul,zero_add] at fl
  rw [hq] at dv ⊢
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
  rw [ln,zero_mul,add_zero] at pm pn
  replace pm:=cop.dvd_of_dvd_mul_left pm
  replace pn:=cop.dvd_of_dvd_mul_left pn
  let g:=EuclideanDomain.gcd t (D.gj 0)
  have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
  have gc:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
  have gg:IsCoprime g (D.gj 0).derivative:=by
    apply (zcop _ _).mpr
    intro x
    by_cases h:zmap x g=0
    · have van {p:K[X]} (d:g∣p):zmap x p=0:=by obtain ⟨u,rfl⟩:=d;rw [map_mul,h,zero_mul]
      exact .inr (simple x (van gt) (van gc))
    exact .inl h
  have div (a:K[X]) (da:t^2*loc U∣(t*H*a).derivative):g∣a:=by
    have d:=gt.trans (AbForce48.jet_deriv50 tn cp ((dvd_mul_right _ _).trans da) ((dvd_mul_right _ _).trans dc))
    rw [derivative_mul] at d
    exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right gc a.derivative)).mp d)
  obtain ⟨a,rfl⟩:=div A da
  obtain ⟨b,rfl⟩:=div B db
  obtain ⟨c,hc⟩:=gc
  have cg:IsCoprime t c:=by
    apply (zcop _ _).mpr
    intro x
    by_contra! h
    have cn:zmap x (D.gj 0)=0:=by rw [hc,map_mul,h.2,mul_zero]
    have gn:zmap x g=0:=by
      unfold g
      rw [EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,h.1,cn]
      ring
    apply simple x h.1 cn
    rw [hc,derivative_mul,map_add,map_mul,map_mul,h.2,gn]
    ring

  rw [hc] at dc pl
  have dh:t∣(t*H).derivative*g:=by
    apply cg.dvd_of_dvd_mul_right
    rw [mul_assoc]
    rw [derivative_mul] at dc
    exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
      ((dvd_pow_self _ (by decide:2≠0)).trans ((dvd_mul_right _ _).trans dc))
  obtain ⟨L,hl⟩:=dh
  obtain ⟨U₁,V,uv⟩:=cp.mul_left (show IsCoprime (loc U^2) H from (cp.of_isCoprime_of_dvd_left et).pow_left)
  have inv (p r:K[X]) (d:t*(loc U)^2∣H*p+r):t*(loc U)^2∣p-(-V)*r:=by
    rw [show p-(-V)*r=V*(H*p+r)+t*(loc U)^2*(U₁*p) by linear_combination -p*uv]
    exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
  let ρ:=-V*L
  have der (p:K[X]) (dp:t^2*loc U∣(t*H*(g*p)).derivative):t*loc U^2∣(g*p).derivative-ρ*p:=by
    replace dp:=dupSqLift50 (derivative_twice_zero _) (derivative_square _) (pow_ne_zero _ tn) dp
    rw [derivative_mul,←mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
      at dp
    rw [mul_assoc t H,mul_assoc t L,←mul_add,mul_assoc t t] at dp
    unfold ρ;rw [mul_assoc (-V) L]
    exact inv _ _ ((mul_dvd_mul_iff_left tn).mp dp)
  have gen (i:Fin 3) (ZZ p:K[X]) (zd:ZZ.derivative=0) (nz:ZZ≠0)
      (hp:t*loc U^2∣(g*p).derivative-ρ*p)
      (di:ZZ*loc U∣Mi D i+ZZ*((g*p).derivative*y)):
      ZZ*loc U^2∣Mi D i-ZZ*(ρ*y*p):=by
    have d:derivative (Mi D i+ZZ*((g*p).derivative*y))=0:=by
      have m0:derivative (Mi D i)=0:=derivative_comp_square _
      have fd:derivative ((g*p).derivative*y)=0:=by rw [derivative_mul,derivative_twice_zero,yd];ring
      rw [map_add,m0,derivative_mul,zd,fd]
      ring
    have e:=dupSqLift50 d zd nz di
    have eo:loc U^2∣(g*p).derivative-ρ*p:=(dvd_mul_left _ _).trans hp
    convert dvd_sub e (mul_dvd_mul (dvd_refl ZZ) (dvd_mul_of_dvd_left eo y)) using 1
    linear_combination -ZZ*ρ*y*p*CharTwo.two_eq_zero (R:=K[X])
  refine ⟨⟨g,a,b,c,ρ,y,cg,ha,hb,hc,?_,?_,?_,der _ da,der _ db,der _ dc⟩⟩
  · simpa only [one_mul] using gen 0 1 c derivative_one one_ne_zero (der _ dc)
      (by simpa only [one_mul] using pl)
  · apply gen 1 (t^2) b (derivative_square _) (pow_ne_zero _ tn) (der _ db)
    rw [hm,pow_two,mul_assoc t t,mul_assoc t t,←mul_add]
    exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pm)
  · apply gen 2 (t^4) a (derivative_fourth _) (pow_ne_zero _ tn) (der _ da)
    rw [hn,show t^4=t^3*t by ring,mul_assoc (t^3) t,mul_assoc (t^3) t,←mul_add]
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
  · unfold H
    exact taper_sum50 (taper_sum50 (taper_mono50 (dvd_mul_right _ _)) (taper_mono50 (dvd_mul_right _ _))) (tap_const50 _ _)
  · unfold H
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (deg_mono50 _ _ (by decide)))) (by simp))
  · simpa [H,coeff_add,coeff_C_mul_X_pow] using p.cop
  · rw [h0,p.a,p.b,p.c]
    unfold H
    simp only [map_mul]
    ring
  · rw [Projective47.f0,p.c,p.b,p.a,sub_eq_iff_eq_add.mp hα₀,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw [derivative_mul,derivative_square,zero_mul,zero_add],
      show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw [derivative_mul,derivative_fourth,zero_mul,zero_add]]
    rw [sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
      sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
    unfold H W A
    simp only [map_mul,map_add,map_neg,map_pow]
    ring
  · exact taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (tap_const50 α₀ t) (taper_gen50 t 1 α₁)) (taper_gen50 t 2 α₂)) (taper_gen50 t 3 α₃)) (taper_gen50 t 4 α₄)) (taper_gen50 t 5 α₅)
  · have plus {u v:BiPoly K}:u.natDegree≤5→v.natDegree≤5→(u+v).natDegree≤5:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
    exact plus (plus (plus (plus (plus (show (C α₀:BiPoly K).natDegree≤5 by simp) (deg_mono50 5 (t^1*α₁) (i:=1) (by decide))) (deg_mono50 5 (t^2*α₂) (i:=2) (by decide))) (deg_mono50 5 (t^3*α₃) (i:=3) (by decide))) (deg_mono50 5 (t^4*α₄) (i:=4) (by decide))) (deg_mono50 5 (t^5*α₅) (i:=5) (by decide))

  · apply Taper.small
    unfold W
    exact (natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (by rw [natDegree_C];decide))
  · unfold W
    exact (natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (by rw [natDegree_C];decide))
theorem duo_down50 {E:K[X]} {F G H:BiPoly K} (h:Duo50 t E F G H) {u:K[X]} (ut:u∣t):Duo50 u E F G H:=by
  have act {q:ℕ} {A:BiPoly K} (v:Taper t A q):Taper u A q:=fun k=>(pow_dvd_pow_of_dvd ut _).trans (v k)
  obtain ⟨g,A,Z₀,hm,fm,at₀,ad,zt,zd⟩:=h.lift
  exact ⟨act h.td,h.hd,h.cop.of_isCoprime_of_dvd_left ut,⟨g,A,Z₀,hm,fm,act at₀,ad,act zt,zd⟩⟩
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
