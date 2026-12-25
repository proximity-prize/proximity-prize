import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.DarbouxM4Lift51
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
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem joint_jet50 (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t):
  Jet50 (x.d a₀ (u.good a₀ h₀).mem).D v.t:=by
 let d:=x.d a₀ (u.good a₀ h₀).mem
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.joint_charge47 x h₀ hq rt
 rw[x.m2 _ (u.good a₀ h₀).mem] at pe
 rw[x.m1 _ (u.good a₀ h₀).mem] at pm
 rw[x.c _ (u.good a₀ h₀).mem] at dc
 have l:7≤ u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.shift47 a₀ (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
  exact (u.joint_comp47 a₀ hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.divis50 d.D v.t (p.r a₀) v.V p.r₁ A B M E m n i
  ((x.a a₀ (u.good a₀ h₀).mem).symm.trans pa) ((x.b a₀ (u.good a₀ h₀).mem).symm.trans pb) pm pe v.tn
  ((x.cform p a₀ (u.good a₀ h₀).mem _ _).symm.trans (u.shift_contact47 x h₀ (e i).property)) da db dc
  (p.r a₀*w.P (z i)) (C (a₀^q)+C ((z i)^q)) (by simp only[map_add,derivative_C,zero_add]) (by unfold m shift47 denom Reduced.u LinearJet.x;ring)
  (by unfold n Pencil.r LinearJet.x;linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (R:K[X]) (h:v.t^2∣v.t*R):v.t∣R:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [←pow_two])
 exact ⟨A,B,M,E,_,_,(x.a a₀ (u.good a₀ h₀).mem).symm.trans pa,(x.b a₀ (u.good a₀ h₀).mem).symm.trans pb,
  pm,pe,rt.symm.mul_right v.cop,sols 5,sols 3,sols 1,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
structure Relief50 (t:K[X]) (f h H:BiPoly K):Prop where
 td:Taper t H 0
 hd:H.natDegree≤4
 cop:IsCoprime t (H.coeff 0)
 lift: ∃(g:K[X]) (A Z₀:BiPoly K),h=C g*H∧f=A+Z₀*H ∧
    Taper t A 0∧A.natDegree≤6∧Taper t Z₀ 1∧Z₀.natDegree≤2
def Part50 (t:K[X]) (H:BiPoly K) (m U D:ℕ) (Q:BiPoly K):Prop:=
 ∃P R:BiPoly K,Q=H^m*P+R∧P.natDegree≤ U∧Taper t R D
variable {t:K[X]} {H f h:BiPoly K} {s n J m U D:ℕ}
theorem Part50.sum {ι:Type} {I:Finset ι} (F:ι→ BiPoly K)
  (all:∀i∈I,Part50 t H m U D (F i)):Part50 t H m U D (∑i∈I,F i):=by
 classical
 induction I using Finset.induction_on with
 | empty=> exact ⟨0,0,by simp,by simp,fun _=>by simp⟩
 | @insert a S ha ih=>
  obtain ⟨P₁,R₁,p₁,d₁,t₁⟩:=all a (Finset.mem_insert_self _ _)
  obtain ⟨P₂,R₂,p₂,d₂,t₂⟩:=ih (fun i hi=>all i (Finset.mem_insert_of_mem hi))
  refine ⟨P₁+P₂,R₁+R₂,?_,(natDegree_add_le _ _).trans (max_le d₁ d₂),?_⟩
  ·rw[Finset.sum_insert ha,p₁,p₂];ring
  ·intro k;rw[coeff_add];exact dvd_add (t₁ k) (t₂ k)
theorem Relief50.slab (p:Relief50 t f h H) (ns:n≤ s) (sj:s≤ J)
  (j:ℕ) (js:j≤ s) (W:BiPoly K) (wd:W.natDegree≤ J-j):
  Part50 t H (s-n) (J+s+4*n) (J-n) (W*f^j*h^(s-j)):=by
 obtain ⟨g,A,Z₀,hg,fg,at₀,ad,zt,zd⟩:=p.lift
 rw[hg,fg,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply Part50.sum
 intro i hi
 have ij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 let P:=W*A^i*Z₀^(j-i)*(↑(j.choose i):BiPoly K)*(C g)^(s-j)
 have e:W*(A^i*(Z₀*H)^(j-i)*↑(j.choose i))*(C g*H)^(s-j)=H^(s-i)*P:=by
  unfold P
  rw[mul_pow,mul_pow,show s-i=(j-i)+(s-j) by omega,pow_add]
  ring
 rw[e]
 by_cases lt:i≤ n
 ·refine ⟨H^(n-i)*P,0,by rw[add_zero,←mul_assoc (H^(s-n)) (H^(n-i)),←pow_add,show s-n+(n-i)=s-i by omega],?_,fun _=>by simp⟩
  have d1:(A^i).natDegree≤ i*6:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ ad
  have d2:(Z₀^(j-i)).natDegree≤(j-i)*2:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ zd
  have d3:(H^(n-i)).natDegree≤(n-i)*4:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ p.hd
  unfold P
  refine natDegree_mul_le.trans ((Nat.add_le_add d3 ?_).trans (show (n-i)*4+(J-j+i*6+(j-i)*2+0+0)≤ J+s+4*n by omega))
  repeat' first | exact d1 | exact d2 | exact wd | refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  all_goals simp[natDegree_pow]
 ·refine ⟨0,H^(s-i)*P,by rw[mul_zero,zero_add],by simp,?_⟩
  have tn:Taper t (↑(j.choose i):BiPoly K) 0:=Taper.small (by simp)
  have tg:Taper t (C g) 0:=Taper.small (by simp)
  have tap:=(p.td.pow (s-i)).mul ((((Taper.small (t:=t) wd).mul (at₀.pow i)).mul (zt.pow (j-i))).mul tn |>.mul (tg.pow (s-j)))
  intro k
  exact (pow_dvd_pow _ (by omega)).trans (tap k)
theorem Relief50.res {F G:ContactPoly K} (p:Relief50 t (F.coeff 0) (F.coeff 1) H)
  (ns:n≤ s) (sj:s≤ J) (gd:∀j,(G.coeff j).natDegree≤ J-j):
  Part50 t H (s-n) (J+s+4*n) (J-n) (F.resultant G 1 s):=by
 rw[resultant_deg1_char2]
 apply Part50.sum
 intro j hj
 exact p.slab ns sj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (gd j)
end Fixed
end
end ProximityPrize.SubmissionBinaryLower.Pole48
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
set_option maxHeartbeats 2000000
variable {t:K[X]}
structure PoleJet50 (D:KerD45Data) (t:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 ρ:K[X]
 κ:K[X]
 cop:IsCoprime t C₀
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*C₀
 m:∃m:K[X],Mi D 1=t*m∧t∣m-κ*C₀
 n:∃n:K[X],Mi D 2=t^3*n∧t∣n-κ*B
 k:t∣κ*A
 da:t∣(g*A).derivative-ρ*A
 db:t∣(g*B).derivative-ρ*B
 dc:t∣(g*C₀).derivative-ρ*C₀
theorem pole_reduce50 (tn:t≠0) (jet:Jet50 D t)
  (simple:∀x:L₀,zmap x t=0→zmap x (D.gj 0)=0→zmap x (D.gj 0).derivative≠0):
  Nonempty (PoleJet50 D t):=by
 obtain ⟨A,B,m,n,H,W,ha,hb,hm,hn,cp,da,db,dc,pm,pn,pk⟩:=jet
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
 have div (a:K[X]) (da:t^2∣(t*H*a).derivative):g∣a:=by
  have d:=gt.trans (AbForce48.jet_deriv50 tn cp da dc)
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
 rw[hc] at dc pm
 have dh:t∣(t*H).derivative*g:=by
  apply cg.dvd_of_dvd_mul_right
  rw[mul_assoc]
  rw[derivative_mul] at dc
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
   ((dvd_pow_self _ (by decide:2≠0)).trans dc)
 obtain ⟨L,hl⟩:=dh
 obtain ⟨U,V,uv⟩:=cp
 have inv (p r:K[X]) (d:t∣H*p+r):t∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(U*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 have der (p:K[X]) (dp:t^2∣(t*H*(g*p)).derivative):t∣(g*p).derivative-(-V*L)*p:=by
  rw[derivative_mul,←mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,←mul_add] at dp
  rw[mul_assoc (-V) L]
  exact inv _ _ ((mul_dvd_mul_iff_left tn).mp dp)
 refine ⟨⟨g,a,b,c,-V*L,-V*(W*g),cg,ha,hb,hc,⟨m,hm,?_⟩,⟨n,hn,?_⟩,?_,der _ da,der _ db,der _ dc⟩⟩
 ·rw[mul_assoc (-V),mul_assoc W]
  exact inv _ _ pm
 ·rw[mul_assoc (-V),mul_assoc W]
  exact inv _ _ pn
 ·rw[mul_assoc (-V),mul_assoc W]
  exact dvd_mul_of_dvd_right pk _
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
theorem taper_sum50 {A B:BiPoly K} {d:ℕ} (a:Taper t A d) (b:Taper t B d):
  Taper t (A+B) d:=fun k=>by rw[coeff_add];exact dvd_add (a k) (b k)
theorem taper_mono50 {d i:ℕ} {u:K[X]} (h:t^(i-d)∣u):
  Taper t (C u*X^i) d:=by
 intro k
 rw[coeff_C_mul_X_pow]
 split_ifs with e
 ·subst k;exact h
 ·exact dvd_zero _
theorem taper_gen50 (t:K[X]) (k:ℕ) (u:K[X]):Taper t (C (t^k*u)*X^k) 0:=by
 apply taper_mono50
 rw[Nat.sub_zero]
 exact dvd_mul_right _ _
theorem tap_const50 (u t:K[X]):Taper t (C u) 0:=Taper.small (by simp)
theorem deg_mono50 (d:ℕ) (u:K[X]) {i:ℕ} (id:i≤ d):
  (C u*X^i).natDegree≤ d:=by
 apply natDegree_mul_le.trans
 simpa using id
theorem pole_expand50 (p:PoleJet50 D t):
  ∃H,Relief50 t D.f0 D.f1 H:=by
 obtain ⟨m,hm,α₂,hα₂⟩:=p.m
 obtain ⟨n,hn,α₄,hα₄⟩:=p.n
 obtain ⟨α₆,hα₆⟩:=p.k
 obtain ⟨α₅,hα₅⟩:=p.da
 obtain ⟨α₃,hα₃⟩:=p.db
 obtain ⟨α₁,hα₁⟩:=p.dc
 let H:BiPoly K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.C₀
 let A:BiPoly K:=C (Mi D 0)+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5+C (t^6*(-α₆))*X^6
 let W:BiPoly K:=C p.ρ*X^1+C (t*p.κ)*X^2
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
 ·rw[Projective47.f0,p.c,p.b,p.a,hm,hn,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,derivative_square,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,derivative_fourth,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
   sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  have q:=congrArg (C:K[X]→+*(BiPoly K)) hα₆
  simp only[map_mul] at q
  linear_combination -(C t)^5*(X:BiPoly K)^6*q
 ·exact taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (tap_const50 (Mi D 0) t) (taper_gen50 t 1 α₁)) (taper_gen50 t 2 α₂)) (taper_gen50 t 3 α₃)) (taper_gen50 t 4 α₄)) (taper_gen50 t 5 α₅)) (taper_gen50 t 6 (-α₆))
 ·have plus {u v:BiPoly K}:u.natDegree≤6→v.natDegree≤6→(u+v).natDegree≤6:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact plus (plus (plus (plus (plus (plus (show (C (Mi D 0):BiPoly K).natDegree≤6 by simp) (deg_mono50 6 (t^1*α₁) (i:=1) (by decide))) (deg_mono50 6 (t^2*α₂) (i:=2) (by decide))) (deg_mono50 6 (t^3*α₃) (i:=3) (by decide))) (deg_mono50 6 (t^4*α₄) (i:=4) (by decide))) (deg_mono50 6 (t^5*α₅) (i:=5) (by decide))) (deg_mono50 6 (t^6*(-α₆)) (i:=6) (by decide))
 ·unfold W
  apply taper_sum50
  ·exact taper_mono50 (i:=1) (u:=p.ρ) (one_dvd _)
  ·exact taper_mono50 (i:=2) (u:=t*p.κ) (by change t^1∣t*p.κ;rw[pow_one];exact dvd_mul_right _ _)
 ·unfold W
  exact (natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (deg_mono50 _ _ (by decide)))
theorem relief_down50 {F G H:BiPoly K} (h:Relief50 t F G H) {u:K[X]} (ut:u∣t):Relief50 u F G H:=by
 have act {q:ℕ} {A:BiPoly K} (v:Taper t A q):Taper u A q:=fun k=>(pow_dvd_pow_of_dvd ut _).trans (v k)
 obtain ⟨g,A,Z₀,hm,fm,at₀,ad,zt,zd⟩:=h.lift
 exact ⟨act h.td,h.hd,h.cop.of_isCoprime_of_dvd_left ut,⟨g,A,Z₀,hm,fm,act at₀,ad,act zt,zd⟩⟩
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
section
variable {t:K[X]} {H f h P Q R:BiPoly K} {s n J m U D:ℕ}
theorem Taper.pull50 (tap:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (pd:P.natDegree≤ U)
  (part:∀l≤ U,t^(l-D)∣(H*P).coeff l):Taper t P D:=by
 intro l
 induction l using Nat.strong_induction_on with
 | ind l ih=>
  by_cases ok:l≤ U
  ·have h:=part l ok
   rw[coeff_mul,←Finset.sum_erase_add _ _ (show (0,l)∈_root_.Finset.HasAntidiagonal.antidiagonal l by simp)] at h
   apply cp.pow_left.dvd_of_dvd_mul_left
   refine (dvd_add_right ?_).mp h
   apply Finset.dvd_sum
   intro jk hj
   have ⟨ne,hj⟩:=Finset.mem_erase.mp hj
   obtain ⟨j,k⟩:=jk
   have e:j+k=l:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hj
   have lt:k< l:=by by_contra! h;exact ne (by simp[show j=0 by omega,show k=l by omega])
   have a:=mul_dvd_mul (tap j) (ih k lt)
   rw[←pow_add] at a
   exact (pow_dvd_pow _ (by omega)).trans a
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< l)]
   exact dvd_zero _
theorem proj_taper50 (e:K[X]) (rt:Taper t R D):Taper t (projection e R) (D+1):=by
 intro k
 rw[proj_coeff]
 have dp:=span_dvd e _ t ((k-D)/2) ((pow_dvd_pow _ (by omega:2*((k-D)/2)≤ k-D)).trans (rt k))
 exact (pow_dvd_pow _ (by omega:k-(D+1)≤2*((k-D)/2))).trans dp
theorem part_order50 (e:K[X]) (part:Part50 t H m U D Q) (even:m%2=0)
  (ht:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (low:∀l≤ U,t^(l-(D+1))∣(projection e Q).coeff l):
  Taper t (projection e Q) (D+1):=by
 obtain ⟨P,R,eQ,pd,rt⟩:=part
 have hp:dXBi (H^m)=0:=by
  rw[show m=m/2+m/2 by omega,pow_add,dXBi_mul,mul_comm (H^(m/2)),CharTwo.add_self_eq_zero]
 have eq:projection e Q= H^m*projection e P+projection e R:=by
  have d:dXBi (H^m*P+R)=dXBi (H^m*P)+dXBi R:=by apply Polynomial.ext;intro k;rw[coeff_dXBi,coeff_add,derivative_add,coeff_add,coeff_dXBi,coeff_dXBi]
  rw[eQ,projection,d,dXBi_mul,hp,projection,projection]
  ring
 have ht0:Taper t (H^m) 0:=by simpa using ht.pow m
 have cp0:IsCoprime t ((H^m).coeff 0):=by rw[coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero];exact cp.pow_right
 have dp:(projection e P).natDegree≤ U:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (pd.trans_lt hk),derivative_zero,mul_zero,zero_add]
 have at₀:=proj_taper50 e rt
 have pt:Taper t (projection e P) (D+1):=by
  apply ht0.pull50 cp0 dp
  intro l hl
  have hy:=low l hl
  rw[eq,coeff_add] at hy
  exact (dvd_add_left (at₀ l)).mp hy
 intro k
 rw[eq,coeff_add]
 exact dvd_add (by simpa using (ht0.mul pt) k) (at₀ k)
end
section
def bonus50 (s J k:ℕ):=min (3*s/10-1) ((k-J-(s+16))/8)
def steps50 (s J k:ℕ):=(k-J)/2+bonus50 s J k
def Col50 (s J d:ℕ):=
 Σ k:Fin (J+4*s+1),Fin ((2*s-steps50 s J k.val)*d)
instance (s J d:ℕ):Fintype (Col50 s J d):=by unfold Col50;infer_instance
def equations50 (e t:K[X]) (s J:ℕ):
  BiPoly K →ₗ[K] (Col50 s J t.natDegree→ K) where
 toFun Q k:=((span e (Q.coeff k.1))%ₘ(t^(4*s))).coeff
  (2*(steps50 s J k.1.val*t.natDegree+k.2))
 map_add' Q R:=by
  funext k
  simp only[coeff_add,span,derivative_add,mul_add,add_add_add_comm,
   add_modByMonic,Pi.add_apply]
 map_smul' c Q:=by
  funext k
  simp only[Polynomial.coeff_smul,span,derivative_smul,mul_smul_comm,←smul_add,
   smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
open B6402MissedFibres
theorem span50 (e t:K[X]) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (Q:BiPoly K) (qd:Q.natDegree≤ J+4*s)
  (base:∀k,(∀l< k,t^(4*s)∣(projection e Q).coeff l)→
    t^(2*steps50 s J k)∣(projection e Q).coeff k)
  (zero:equations50 e t s J Q=0):
  C (t^(4*s))∣projection e Q:=by
 refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases kn:k≤ J+4*s
  ·have h:=base k ih
   rw[show 4*s=2*(2*s) by omega]
   have dl:t^(2*steps50 s J k)∣span e (Q.coeff k):=by rw[proj_coeff] at h;exact h
   have ei:span e (span e (Q.coeff k))=span e (Q.coeff k):=by
    rw[span,span_flat _ _ de,mul_zero,add_zero]
   have pp:=slice_cancel e (span e (Q.coeff k)) t (steps50 s J k) (2*s) de dl monic (by
    intro i
    rw[ei,show 2*(2*s)=4*s by omega]
    exact congrFun zero ⟨⟨k,Nat.lt_succ_of_le kn⟩,i⟩)
   rw[ei] at pp
   rw[proj_coeff]
   exact pp
  ·rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),derivative_zero,mul_zero,zero_add]
   exact dvd_zero _
theorem tests50 (e t:K[X]) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (h f H Q:BiPoly K) (fl:flow f h Q=0)
  (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
  (qd:Q.natDegree≤ J+4*s) (tap:Taper t Q J)
  (even:s%2=0) (sj:s≤ J) (cp:Relief50 t f h H)
  (part:∀n≤ s,Part50 t H (s-n) (J+s+4*n) (J-n) Q)
  (zero:equations50 e t s J Q=0):
  C (t^(4*s))∣Q:=by
 apply recover t e h f Q fl fx cop
 refine span50 e t s J monic de Q qd ?_ zero
 intro k ih
 by_cases hb:bonus50 s J k=0
 ·rw[proj_coeff,steps50,hb,add_zero]
  exact span_dvd e _ t _ ((pow_dvd_pow _ (by omega:2*((k-J)/2)≤ k-J)).trans (tap k))
 let n:=2*(bonus50 s J k+1)
 have bd:n≤ s∧J+s+4*n< k∧s+5*n≤4*s:=by
  unfold n
  unfold bonus50 at *
  omega
 have ep:=part_order50 e (part n bd.1) (by unfold n;omega) cp.td cp.cop (by
  intro l hl
  exact (pow_dvd_pow _ (by omega:l-(J-n+1)≤4*s)).trans (ih l (by omega)))
 exact (pow_dvd_pow _ (by unfold steps50;unfold n;omega:2*steps50 s J k≤ k-(J-n+1))).trans (ep k)
end
section
structure Duo50 (t e:K[X]) (f h H:BiPoly K):Prop where
 td:Taper t H 0
 hd:H.natDegree≤4
 cop:IsCoprime t (H.coeff 0)
 lift: ∃(g:K[X]) (A Z₀:BiPoly K),h=C g*H∧f=C (e^2)*A+Z₀*H ∧
    Taper t A 0∧A.natDegree≤5∧Taper t Z₀ 1∧Z₀.natDegree≤1
def Pair50 (t e:K[X]) (H:BiPoly K) (m U D n:ℕ) (Q:BiPoly K):Prop:=
 ∃P R:BiPoly K,Q=H^m*P+C (e^(2*n))*R∧P.natDegree≤ U∧Taper t R D
variable {t e:K[X]} {H f h:BiPoly K} {s n J m U D:ℕ}
theorem Pair50.sum {ι:Type} {I:Finset ι} (F:ι→ BiPoly K)
  (all:∀i∈I,Pair50 t e H m U D n (F i)):Pair50 t e H m U D n (∑i∈I,F i):=by
 classical
 induction I using Finset.induction_on with
 | empty=> exact ⟨0,0,by simp,by simp,fun _=>by simp⟩
 | @insert a S ha ih=>
  obtain ⟨P₁,R₁,p₁,d₁,t₁⟩:=all a (Finset.mem_insert_self _ _)
  obtain ⟨P₂,R₂,p₂,d₂,t₂⟩:=ih (fun i hi=>all i (Finset.mem_insert_of_mem hi))
  refine ⟨P₁+P₂,R₁+R₂,?_,(natDegree_add_le _ _).trans (max_le d₁ d₂),?_⟩
  ·rw[Finset.sum_insert ha,p₁,p₂];ring
  ·intro k;rw[coeff_add];exact dvd_add (t₁ k) (t₂ k)
theorem Duo50.slab (p:Duo50 t e f h H) (ns:n≤ s) (sj:s≤ J)
  (j:ℕ) (js:j≤ s) (W:BiPoly K) (wd:W.natDegree≤ J-j):
  Pair50 t e H (s-n) (J+4*n) (J-n) n (W*f^j*h^(s-j)):=by
 obtain ⟨g,A,Z₀,hg,fg,at₀,ad,zt,zd⟩:=p.lift
 rw[hg,fg,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply Pair50.sum
 intro i hi
 have ij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 let P₀:=W*A^i*Z₀^(j-i)*(↑(j.choose i):BiPoly K)*(C g)^(s-j)
 let P:=(C (e^2))^i*P₀
 have ei:W*((C (e^2)*A)^i*(Z₀*H)^(j-i)*↑(j.choose i))*(C g*H)^(s-j)=H^(s-i)*P:=by
  unfold P P₀
  rw[mul_pow,mul_pow,show s-i=(j-i)+(s-j) by omega,pow_add]
  ring
 rw[ei]
 by_cases lt:i≤ n
 ·refine ⟨H^(n-i)*P,0,by rw[mul_zero,add_zero,←mul_assoc (H^(s-n)) (H^(n-i)),←pow_add,show s-n+(n-i)=s-i by omega],?_,fun _=>by simp⟩
  have d1:(A^i).natDegree≤ i*5:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ ad
  have d2:(Z₀^(j-i)).natDegree≤(j-i)*1:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ zd
  have d3:(H^(n-i)).natDegree≤(n-i)*4:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ p.hd
  unfold P P₀
  refine natDegree_mul_le.trans ((Nat.add_le_add d3 ?_).trans (show (n-i)*4+(0+(J-j+i*5+(j-i)*1+0+0))≤ J+4*n by omega))
  repeat' first | exact d1 | exact d2 | exact wd | refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  all_goals simp[natDegree_pow]
 ·refine ⟨0,H^(s-i)*P₀*(C (e^2))^(i-n),?_,by simp,?_⟩
  ·rw[mul_zero,zero_add,pow_mul,map_pow]
   unfold P
   rw[show (C (e^2))^i=(C (e^2))^n*(C (e^2))^(i-n) by rw[←pow_add,Nat.add_sub_of_le (by omega)]]
   ring
  have tn:Taper t (↑(j.choose i):BiPoly K) 0:=Taper.small (by simp)
  have tg:Taper t (C g) 0:=Taper.small (by simp)
  have tap:=(p.td.pow (s-i)).mul ((((Taper.small (t:=t) wd).mul (at₀.pow i)).mul (zt.pow (j-i))).mul tn |>.mul (tg.pow (s-j)))
  have ta:Taper t ((C (e^2))^(i-n)) 0:=Taper.small (by simp[natDegree_pow])
  intro k
  exact (pow_dvd_pow _ (by omega)).trans ((tap.mul ta) k)
theorem Duo50.res {F G:ContactPoly K} (p:Duo50 t e (F.coeff 0) (F.coeff 1) H)
  (ns:n≤ s) (sj:s≤ J) (gd:∀j,(G.coeff j).natDegree≤ J-j):
  Pair50 t e H (s-n) (J+4*n) (J-n) n (F.resultant G 1 s):=by
 rw[resultant_deg1_char2]
 apply Pair50.sum
 intro j hj
 exact p.slab ns sj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (gd j)
end
section
variable {t T E:K[X]} {H f h P Q R:BiPoly K} {s n J m U D:ℕ}
theorem Taper.pullDuo (tap:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (et:E∣t) (d:ℕ) (pd:P.natDegree≤ U)
  (part:∀l≤ U,t^(l-D)*E^d∣(H*P).coeff l): ∀l,t^(l-D)*E^d∣P.coeff l:=by
 intro l
 induction l using Nat.strong_induction_on with
 | ind l ih=>
  by_cases ok:l≤ U
  ·have h:=part l ok
   rw[coeff_mul,←Finset.sum_erase_add _ _ (show (0,l)∈_root_.Finset.HasAntidiagonal.antidiagonal l by simp)] at h
   apply (cp.pow_left.mul_left (cp.of_isCoprime_of_dvd_left et).pow_left).dvd_of_dvd_mul_left
   refine (dvd_add_right ?_).mp h
   apply Finset.dvd_sum
   intro jk hj
   have ⟨ne,hj⟩:=Finset.mem_erase.mp hj
   obtain ⟨j,k⟩:=jk
   have e:j+k=l:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hj
   have lt:k< l:=by by_contra! h;exact ne (by simp[show j=0 by omega,show k=l by omega])
   have a:=mul_dvd_mul (tap j) (ih k lt)
   rw[←mul_assoc,←pow_add] at a
   exact (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl _)).trans a
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< l)]
   exact dvd_zero _
theorem pair_order50 (e:K[X]) (part:Pair50 t E H m U D n Q) (et:E∣t) {r:ℕ} (rn:r≤ n) (even:m%2=0)
  (ht:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (low:∀l≤ U,t^(l-(D+1))*E^(2*r)∣(projection e Q).coeff l):
  ∀l,t^(l-(D+1))*E^(2*r)∣(projection e Q).coeff l:=by
 obtain ⟨P,R,eQ,pd,rt⟩:=part
 have hp:dXBi (H^m)=0:=by
  rw[show m=m/2+m/2 by omega,pow_add,dXBi_mul,mul_comm (H^(m/2)),CharTwo.add_self_eq_zero]
 have eq:projection e Q= H^m*projection e P+C (E^(2*n))*projection e R:=by
  let b:BiPoly K:=C (E^(2*n))
  have d:dXBi (H^m*P+b*R)=dXBi (H^m*P)+dXBi (b*R):=by apply Polynomial.ext;intro k;rw[coeff_dXBi,coeff_add,derivative_add,coeff_add,coeff_dXBi,coeff_dXBi]
  have hb:dXBi b=0:=by
   apply Polynomial.ext;intro k
   simp only[b,coeff_dXBi,coeff_C,coeff_zero]
   split<;>simp only[even_pow,derivative_zero]
  rw[eQ,projection,d,dXBi_mul,dXBi_mul b,hp,hb,projection,projection]
  unfold b
  ring
 have ht0:Taper t (H^m) 0:=by simpa using ht.pow m
 have cp0:IsCoprime t ((H^m).coeff 0):=by rw[coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero];exact cp.pow_right
 have dp:(projection e P).natDegree≤ U:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (pd.trans_lt hk),derivative_zero,mul_zero,zero_add]
 have at₀(l:ℕ):t^(l-(D+1))*E^(2*r)∣(C (E^(2*n))*projection e R).coeff l:=by
  rw[coeff_C_mul,mul_comm (E^(2*n))]
  exact mul_dvd_mul (proj_taper50 e rt l) (pow_dvd_pow _ (by omega))
 have pt:∀l,t^(l-(D+1))*E^(2*r)∣(projection e P).coeff l:=by
  apply ht0.pullDuo cp0 et _ dp
  intro l hl
  have hy:=low l hl
  rw[eq,coeff_add] at hy
  exact (dvd_add_left (at₀ l)).mp hy
 intro k
 rw[eq,coeff_add]
 refine dvd_add ?_ (at₀ k)
 rw[coeff_mul]
 apply Finset.dvd_sum
 intro jk hj
 obtain ⟨j,l⟩:=jk
 have e:j+l=k:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hj
 have a:=mul_dvd_mul (ht0 j) (pt l)
 rw[←mul_assoc,←pow_add] at a
 exact (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl _)).trans a
end
section
theorem slice_duo (e P t a:K[X]) (n:ℕ) (de:e.derivative=1)
  (an:a≠0) (dl:a^2∣P) (at₀:a∣t^n) (monic:Monic t)
  (test:∀i:Fin (n*t.natDegree-a.natDegree),
   ((span e P)%ₘ(t^(2*n))).coeff (2*(a.natDegree+i))=0):
  t^(2*n)∣span e P:=by
 have hd:=span_dvd e P a 1 (by rwa [mul_one])
 let R:=(span e P)%ₘ(t^(2*n))
 have mon:=monic.pow (2*n)
 have flat:R.derivative=0:=mod_flat _ _ mon (span_flat _ _ de) (even_pow _ _)
 apply (modByMonic_eq_zero_iff_dvd mon).mp
 change R=0
 by_contra rn
 have div:a^2∣R:=by
  unfold R
  rw[modByMonic_eq_sub_mul_div]
  exact dvd_sub hd (dvd_mul_of_dvd_left (show a^2∣t^(2*n) by rw[mul_comm 2 n,pow_mul];exact pow_dvd_pow_of_dvd at₀ _) _)
 have low:=natDegree_le_of_dvd div rn
 have high:degree R< degree (t^(2*n)):=degree_modByMonic_lt _ mon
 rw[degree_eq_natDegree rn,degree_eq_natDegree mon.ne_zero,Nat.cast_lt,natDegree_pow] at high
 rw[natDegree_pow] at low
 have eq:R.coeff R.natDegree=0:=by
  rcases (show ∃m:ℕ,R.natDegree=2*m∨R.natDegree=2*m+1 from ⟨R.natDegree/2,by omega⟩)
    with ⟨m,hm|hm⟩
  ·rw[mul_assoc] at high
   have h:m-a.natDegree< n*t.natDegree-a.natDegree:=by omega
   have e:=test ⟨_,h⟩
   change R.coeff (2*(a.natDegree+(m-a.natDegree)))=0 at e
   rwa [show 2*(a.natDegree+(m-a.natDegree))=R.natDegree by omega] at e
  ·have h:=congrArg (fun Q:K[X]=>Q.coeff (2*m)) flat
   simp only[coeff_derivative,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,
    CharTwo.two_eq_zero (R:=K),zero_mul,zero_add,mul_one] at h
   rwa [hm]
 exact leadingCoeff_ne_zero.mpr rn eq
def unit50 (s J k:ℕ):=min (2*s/5) ((k-J)/8-1)
def lo50 (s J k:ℕ):=5*unit50 s J k
def hi50 (s J k:ℕ):=min (2*s) (7*unit50 s J k)
def debit50 (s J k d l:ℕ):=lo50 s J k*d+(hi50 s J k-lo50 s J k)*l
def Price50 (s J d l:ℕ):=
 Σ k:Fin (J+4*s+1),Fin (2*s*d-debit50 s J k.val d l)
instance (s J d l:ℕ):Fintype (Price50 s J d l):=by unfold Price50;infer_instance
def bar50 (t E:K[X]) (s J k:ℕ):=t^(lo50 s J k)*E^(hi50 s J k-lo50 s J k)
theorem bound50 (t E:K[X]) (et:E∣t) (s J k:ℕ):
  bar50 t E s J k∣t^(2*s):=by
 refine (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd et _)).trans ?_
 rw[←pow_add]
 apply pow_dvd_pow
 unfold lo50 hi50 unit50
 omega
def equationsDuo (e t E:K[X]) (s J:ℕ):
  BiPoly K →ₗ[K] (Price50 s J t.natDegree E.natDegree→ K) where
 toFun Q k:=((span e (Q.coeff k.1))%ₘ(t^(4*s))).coeff
  (2*(debit50 s J k.1.val t.natDegree E.natDegree+k.2))
 map_add' Q R:=by
  funext k
  simp only[coeff_add,span,derivative_add,mul_add,add_add_add_comm,
   add_modByMonic,Pi.add_apply]
 map_smul' c Q:=by
  funext k
  simp only[Polynomial.coeff_smul,span,derivative_smul,mul_smul_comm,←smul_add,
   smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
open B6402MissedFibres
theorem spanDuo (e t E:K[X]) (et:E∣t) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (Q:BiPoly K) (qd:Q.natDegree≤ J+4*s)
  (base:∀k,(∀l< k,t^(4*s)∣(projection e Q).coeff l)→
    (bar50 t E s J k)^2∣(projection e Q).coeff k)
  (zero:equationsDuo e t E s J Q=0):
  C (t^(4*s))∣projection e Q:=by
 refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases kn:k≤ J+4*s
  ·have h:=base k ih
   rw[show 4*s=2*(2*s) by omega]
   have dl:(bar50 t E s J k)^2∣span e (Q.coeff k):=by rw[proj_coeff] at h;exact h
   have ei:span e (span e (Q.coeff k))=span e (Q.coeff k):=by
    rw[span,span_flat _ _ de,mul_zero,add_zero]
   have bound:=bound50 t E et s J k
   have bn:=ne_zero_of_dvd_ne_zero (pow_ne_zero _ monic.ne_zero) bound
   have en:=ne_zero_of_dvd_ne_zero monic.ne_zero et
   have bd:(bar50 t E s J k).natDegree=debit50 s J k t.natDegree E.natDegree:=by
    rw[bar50,natDegree_mul (pow_ne_zero _ monic.ne_zero) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
    rfl
   have pp:=slice_duo e (span e (Q.coeff k)) t (bar50 t E s J k) (2*s) de bn dl bound monic (by
    rw[bd]
    intro i
    rw[ei,show 2*(2*s)=4*s by omega]
    exact congrFun zero ⟨⟨k,Nat.lt_succ_of_le kn⟩,i⟩)
   rw[ei] at pp
   rw[proj_coeff]
   exact pp
  ·rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),derivative_zero,mul_zero,zero_add]
   exact dvd_zero _
end
section
open B6402MissedFibres
theorem testDuo (e t E:K[X]) (et:E∣t) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (h f H Q:BiPoly K) (fl:flow f h Q=0)
  (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
  (qd:Q.natDegree≤ J+4*s) (tap:Taper t Q J)
  (even:s%2=0) (sj:s≤ J) (cp:Duo50 t E f h H)
  (part:∀n≤ s,Pair50 t E H (s-n) (J+4*n) (J-n) n Q)
  (zero:equationsDuo e t E s J Q=0):
  C (t^(4*s))∣Q:=by
 apply recover t e h f Q fl fx cop
 refine spanDuo e t E et s J monic de Q qd ?_ zero
 intro k ih
 let a:=unit50 s J k
 let d:=hi50 s J k-lo50 s J k
 by_cases hb:unit50 s J k=0
 ·simp[bar50,hi50,lo50,hb]
 have bd:2*a≤ s∧J+4*(2*a)< k∧d≤2*a ∧
   2*lo50 s J k≤ k-(J-2*a+1)∧J+4*(2*a)-(J-2*a+1)+2*d≤4*s:=by
  unfold d hi50 lo50 a unit50;unfold unit50 at hb
  omega
 have ep:=pair_order50 e (part (2*a) bd.1) et bd.2.2.1 (by omega) cp.td cp.cop (by
  intro l hl
  apply dvd_trans _ (ih l (by omega))
  refine (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd et _)).trans ?_
  rw[←pow_add]
  exact pow_dvd_pow _ (by omega))
 rw[bar50,mul_pow,←pow_mul,←pow_mul]
 exact (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by unfold d;omega))).trans (ep k)
end
section
theorem batches50 (n:ℕ):(∑k∈Finset.range (8*n),(k/8+1))=4*n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 8*(n+1)=8*n+8 by omega,Finset.sum_range_add,ih]
  have v:(∑k∈Finset.range 8,((8*n+k)/8+1))=8*(n+1):=by
   calc
    _ = ∑_∈Finset.range 8,(n+1):=by
     apply Finset.sum_congr rfl
     intro k hk;replace hk:=Finset.mem_range.mp hk;omega
    _=_:=by simp
  rw[v];ring
theorem block50 (f:ℕ→ℕ) (n k r a:ℕ) (size:8*n+k=8785) (bound:∀j∈Finset.range 22338,f j≤4400)
  (start:∀i<13553,f i=0)
  (mid:∀i<8*n,f (13553+i)=r*(i/8+1))
  (last:∀i< k,f (13553+(8*n+i))=a):
  (∑i∈Finset.range 22338,(4400-f i))+r*(4*n*(n+1))+k*a=22338*4400:=by
 have eq:(∑i∈Finset.range 22338,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 22338=13553+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 13553) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[←batches50,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,←eq,←Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 22338,(4400:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem prices50 (d l:ℕ) (le:l≤ d):
  Fintype.card (Price50 2200 13537 d l)=75103600*(d-l)+70678464*l:=by
 have lo:(∑i∈Finset.range 22338,(4400-lo50 2200 13537 i))=75103600:=by
  have:=block50 (lo50 2200 13537) 879 1753 5 4400 (by decide)
   (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega) (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega)
  exact (show ∀u:ℕ,u+5*(4*879*(879+1))+1753*4400=22338*4400→u=75103600 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 22338,(4400-hi50 2200 13537 i))=70678464:=by
  have:=block50 (hi50 2200 13537) 628 3761 7 4400 (by decide)
   (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega) (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega)
  exact (show ∀u:ℕ,u+7*(4*628*(628+1))+3761*4400=22338*4400→u=70678464 by intro u;omega) _ this
 unfold Price50
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2200*d-debit50 2200 13537 k d l
 rw[Fin.sum_univ_eq_sum_range f,←lo,←hi,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f debit50
 have E:lo50 2200 13537 i≤ hi50 2200 13537 i∧hi50 2200 13537 i≤4400:=by
  unfold lo50 hi50 unit50;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2200=4400 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
