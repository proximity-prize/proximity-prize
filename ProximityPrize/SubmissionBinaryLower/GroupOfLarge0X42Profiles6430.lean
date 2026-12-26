import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaTall52

set_option linter.all false

section UnitBetaBase60
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
private theorem determinant_node_bounds_local (k:ℕ) (a H ρ τ yₙ θ γ m p:ℤ)
  (an:0≤ a) (Hn: -1≤ H) (Hhigh:2≤ k→0≤ H) (τn:0≤τ)
  (yn:yₙ=(if 0<τ then 1 else 0)) (det:γ=a+2*ρ)
  (p_lower:m+betaContactConstant k≤2*p)
  (w_lower:5*m+betaWronskianConstant k≤2*θ)
  (tri:min (θ-m) p≤1+γ)
  (unique:a+3+yₙ+4*ρ-8*τ<a-4*m →
   a+3+yₙ+4*ρ-8*τ<1+H-2*m →
   betaContactConstant k≤ a+3+yₙ+4*ρ-8*τ):
  (1≤ k→0≤γ) ∧ -1≤γ∧(0≤ m→m≤2*γ+2-betaContactConstant k):=by
 have e:betaContactConstant k≤ betaWronskianConstant k:=by
  simp only[betaContactConstant,betaWronskianConstant]
  split_ifs<;>omega
 have nonneg_m (hm:0≤ m):m≤2*γ+2-betaContactConstant k:=by omega
 have neg_m (hm:m<0):betaContactConstant k≤ a+3+yₙ+4*ρ-8*τ:=by
  have cA:betaContactConstant k≤ a-4*m:=by
   unfold betaContactConstant
   split_ifs<;>omega
  have cB:betaContactConstant k≤1+H-2*m:=by
   unfold betaContactConstant
   split_ifs with hi pos
   ·have:=Hhigh hi;omega
   ·omega
   ·omega
  by_contra! low
  have:=unique (by omega) (by omega)
  omega
 refine ⟨?_, ?_,nonneg_m⟩
 ·intro hk
  by_cases hm:0≤ m
  ·have h:=nonneg_m hm
   unfold betaContactConstant at h
   split_ifs at h<;>omega
  ·have h:=neg_m (by omega)
   unfold betaContactConstant at h
   split_ifs at h<;>split_ifs at yn<;>omega
 ·by_cases hm:0≤ m
  ·have h:=nonneg_m hm
   unfold betaContactConstant at h
   split_ifs at h<;>omega
  ·have h:=neg_m (by omega)
   unfold betaContactConstant at h
   split_ifs at h<;>split_ifs at yn<;>omega
private theorem min_half_le {m c p θ γ:ℤ} (hp:m+c≤2*p) (ht:min (θ-m) p≤1+γ):
  min ((m+c+1)/2) (θ-m)≤1+γ:=by
 omega
theorem native_beta_node_orders_k3 {D:KerD45Data} {S:KerD45Syzygy D}
  {p q r:Fld[X]} (B:NativeFlatBetaData S p q r) (i:I) (small:D.k i≤4)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:Fld[X],liftY.derivative=0∧(X-C x)^8∣liftY-C (D.y i) ∧
   planeValue S+planeMap liftY≠0 ∧
   BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x)
    (ord x (planeMap (D.gj 1)/planeMap Ndom))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
    (q.rootMultiplicity x) (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) ∧
   (D.k i=3→2≤ ord x (planeMap (D.gj 1)/planeMap Ndom)) ∧
   (D.k i=3→((D.gj 2).rootMultiplicity x:ℤ)=1 →
    0 ≤ -ord x (planeValue S+planeMap liftY) →
    -ord x (planeValue S+planeMap liftY)≤2*ord x B.rootK-5) ∧
   20*(-ord x B.R)≤7*((D.gj 2).rootMultiplicity x:ℤ)+16*(B.d.rootMultiplicity x:ℤ)+20:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=Ndom
 let k:=D.k i
 let δ:=S.p.comp (X^2)
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 have an:=D.g2_ne_zero
 have md:=locator_structure.1
 have lc:=locator_structure.2.1
 have mder:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=> mder (by rw[y,derivative_zero])
 have mOrder:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (locator_root i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
  rw[md,rootMultiplicity_C] at u
  change 0<M.rootMultiplicity x at h
  clear * - u h;omega
 have ordM:ord x (planeMap M)=1:=by rw[ord_algebraMap,mOrder,Nat.cast_one]
 let v:=planeValue S
 obtain ⟨liftY,flat,jets,Ve,he,pne,rne⟩:=exists_flat_quartic_lift x (D.y i)
  (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v
  (nz _ an) (nz _ qn)
 let V:=v+planeMap liftY
 change V≠0 at Ve
 let U:=S.R+δ*liftY
 let h:=D.f1.eval liftY
 let P:=p+q*liftY
 let rr:=r+q*liftY^2
 have hf:h=a*liftY^4+b*liftY^2+c:=by
  unfold h
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun y=>
  he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have pn:P≠0:=fun y=>
  pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg planeMap y)
 have rn:rr≠0:=fun y=>
  rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have dn:δ≠0:=fun y=> S.hp ((comp_X_sq_eq_zero_iff _).mp y)
 have Vq:V=planeMap U/planeMap δ:=by
  have:=nz _ dn
  unfold V U v planeValue
  simp only[map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap liftY=_
  field_simp
 have un:U≠0:=fun y=> Ve (by rw[Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=native_mixed_wronskian_contacts S i small p q r liftY flat jets un p2 q2 r2 pn rn
 let m:= -ord x V
 let aa:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (planeMap b/planeMap M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let yₙ:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.rootK
 have Hform:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H
  rw[ord_fraction x bn mn,mOrder,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (native_middle_contact (D:=D) i)
 change 2*k-1≤ h.rootMultiplicity x at hC
 change 2*k-3≤ b.rootMultiplicity x at hB
 have Hhigh:2≤ k→0≤ H:=by rw[Hform];clear * - hB;omega
 have Hthree:k=3→2≤ H:=by rw[Hform];clear * - hB;omega
 have c0:betaContactConstant k≤(h.rootMultiplicity x:ℤ):=by
  unfold betaContactConstant
  clear * - hC;split_ifs<;>omega
 have rform:planeMap rr=planeMap q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[B.centre]
  dsimp only[v]
  ring
 have ordR:=congrArg (ord x) rform
 rw[ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap] at ordR
 have ordR':(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[ordR]
  dsimp only[θ,m]
  ring
 have cp':min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4)) ≤
   2*(P.rootMultiplicity x:ℤ)-m:=by
  change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4)) ≤
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m];clear * - cp;omega
 have cr':min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))≤2*θ-5*m:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2)) ≤
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[ordR'] at cr
  dsimp only[m] at cr ⊢
  clear * - cr;omega
 have pContact:m+betaContactConstant k≤2*(P.rootMultiplicity x:ℤ):=by
  unfold betaContactConstant
  clear * - cp' hC;split_ifs<;>omega
 have rContact:5*m+betaWronskianConstant k≤2*θ:=by
  unfold betaWronskianConstant
  clear * - cr' hC hB;split_ifs<;>omega
 have shiftDet:(planeMap P)^2+planeMap q*planeMap rr=(planeMap M)^2*B.rootK^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.determinant +
   CharTwo.two_eq_zero (R:=E)*(planeMap q)^2*(planeMap liftY)^2
 have knLine:planeMap q*V+planeMap P=planeMap M*B.rootK:=by
  rw[rform] at shiftDet
  have eq:(planeMap q*V+planeMap P)^2=(planeMap M*B.rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination shiftDet
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=> z.trans (CharTwo.neg_eq _))
 have tri:=(ord_triangle_of_add x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
 rw[ord_mul _ (nz _ qn) Ve,ord_mul _ (nz _ mn) B.rootK_ne,ordM,
  ord_algebraMap,ord_algebraMap] at tri
 have tri':min (θ-m) (P.rootMultiplicity x:ℤ)≤1+γ:=by
  dsimp only[θ,m,γ]
  clear * - tri;omega
 have k3Pole:k=3→aa=1→0≤ m→m≤2*γ-5:=by
  intro hk ha hm
  have hC5:(5:ℤ)≤(h.rootMultiplicity x:ℤ):=by clear * - hk hC;omega
  have hB3:(3:ℤ)≤(b.rootMultiplicity x:ℤ):=by clear * - hk hB;omega
  have hp7:m+7≤2*(P.rootMultiplicity x:ℤ):=by clear * - cp' hC5 ha hk;omega
  have hr9:5*m+9≤2*θ:=by clear * - cr' hB3 hC5 hk;omega
  clear * - tri' hp7 hr9 hm;omega
 obtain ⟨gc,gc4,rootForm⟩:=B.rootK_form
 have gcne:gc≠0:=fun z=> lc (by rw[← gc4,z,zero_pow (by decide)])
 have gammaEq:γ=aa+2*ρ:=by
  unfold γ
  rw[rootForm,
   ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
   ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
   ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,
   ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only[aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have srcEq:yₙ=(if 0<τ then 1 else 0):=by
  have cl:=beta_source_root_classification M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  by_cases hd:B.d.eval x=0
  ·have pos:=(rootMultiplicity_pos B.d_ne).mpr hd
   have vv:=((cl.1 hd).2.2 (locator_root i))
   have tpos:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast pos
   have y₁:yₙ=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw[vv,Nat.cast_one]
   rw[y₁,ite_eq_left tpos]
  ·have ev:B.source.eval x≠0:=by
    rw[B.source_form,eval_add,eval_mul,eval_pow,eval_pow,locator_root i,zero_mul,zero_add]
    exact pow_ne_zero 8 hd
   have t0:τ=0:=by
    change ((B.d.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have y₀:yₙ=0:=by
    change ((B.source.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw[y₀,ite_eq_right (by clear * - t0;omega)]
 have srcNe:B.source≠0:=by
  intro z
  have d:=B.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
 let f₁:=rationalOdd (nativeBetaCoefficient D)/(planeMap B.e)^4
 have f₁n:f₁≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
 have f₁ord:=congrArg (ord x) B.wronskian_form
 change ord x (planeMap q)=ord x (f₁*(planeMap B.d)^4) at f₁ord
 rw[ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)),ord_pow _ (nz _ B.d_ne),
  ord_algebraMap,ord_algebraMap] at f₁ord
 have fb:nativeBetaCoefficient D=planeMap a*(planeMap b/planeMap M):=by
  unfold nativeBetaCoefficient a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form
 change ord x (planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D) =
  ord x (f₁^2*planeMap B.source) at ff
 rw[fb,ord_mul _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
  ord_mul _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),ord_mul _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
  ord_pow _ f₁n,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
 have orderSum:2*θ=aa+H-yₙ+8*τ:=by
  norm_num only [Nat.cast_ofNat] at f₁ord ff
  change θ=ord x f₁+4*τ at f₁ord
  change 0+(aa+H)=2*ord x f₁+yₙ at ff
  clear * - ff f₁ord;omega
 let A₁:=planeMap a*V^4
 let A₂:=planeMap b*V^2
 let A₃:=planeMap a*(planeMap M)^3*planeMap B.source*B.R^4/(planeMap B.d)^8
 have A₁n:A₁≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
 have A₂n:A₂≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
 have A₃n:A₃≠0:=div_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
   (pow_ne_zero 4 B.R_ne))
  (pow_ne_zero 8 (nz _ B.d_ne))
 have sum:planeMap h=A₁+A₂+A₃:=by
  simp only[hf,map_add,map_mul,map_pow]
  rw[B.quartic_value]
  unfold A₁ A₂ A₃
  rw[show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
   show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
  dsimp only[a,b,M,v]
  ring
 have aone:ord x A₁=aa-4*m:=by
  unfold A₁
  rw[ord_mul _ (nz _ an) (pow_ne_zero 4 Ve),ord_pow _ Ve,ord_algebraMap]
  dsimp only[aa,m]
  ring
 have atwo:ord x A₂=1+H-2*m:=by
  unfold A₂
  rw[ord_mul _ (nz _ bn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap,Hform]
  dsimp only[m]
  ring
 have athree:ord x A₃=aa+3+yₙ+4*ρ-8*τ:=by
  unfold A₃
  rw[ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
    (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne)),
   ord_mul _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
    (pow_ne_zero 4 B.R_ne),
   ord_mul _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
   ord_mul _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),
   ord_pow _ (nz _ mn),ord_pow _ B.R_ne,ord_pow _ (nz _ B.d_ne),
   ordM,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  dsimp only[aa,yₙ,ρ,τ]
  ring
 have low (u:ℤ) (low:betaUniqueMinimum u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   ord x (planeMap h)=u:=by
  rw[← aone,← atwo,← athree] at low
  rcases low with ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩
  ·rw[sum,ord_sum_three_unique_least x A₁n A₂n A₃n e₁ e₂]
  ·rw[sum,add_comm A₁ A₂,ord_sum_three_unique_least x A₂n A₁n A₃n e₁ e₂]
  ·rw[sum,show A₁+A₂+A₃=A₃+A₁+A₂ by ring,ord_sum_three_unique_least x A₃n A₁n A₂n e₁ e₂]
 have deriv (P:Fld[X]) (Pn:P≠0) (n:ℕ) (divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (planeMap P*V)) % 2=1):(n:ℤ)≤ ord x (planeMap P*V)-1:=by
  have der:=rational_derivative_odd_order x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:planeMap P*V=planeMap (P*U)/planeMap δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢
  have cb:=rational_derivative_contact_of_dvd x (P*U) δ dn (derivative_comp_square _) n divides
  exact cb.elim (fun z=> (der.1 z).elim) (fun le=> by rw[der.2] at le;exact le)
 obtain ⟨dc,db,da⟩:=native_derivative_contacts_of_flat_lift S i small liftY flat jets
 have unique (u:ℤ) (least:betaUniqueMinimum u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)):
   betaContactConstant k≤ u∧((u-m) % 2=1→(betaDerivativeConstant k:ℤ)≤ u-m-1):=by
  have mu:=low u least
  refine ⟨by rw[ord_algebraMap] at mu;clear * - mu c0;omega, ?_⟩
  intro odd
  have prod:=ord_mul x (nz _ hn) Ve
  rw[mu] at prod
  have prod':ord x (planeMap h*V)=u-m:=by
   rw[prod];dsimp only[m];ring
  have nle:betaDerivativeConstant k≤2*k:=by unfold betaDerivativeConstant;clear * - k;split_ifs<;>omega
  have cb:=deriv h hn (betaDerivativeConstant k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw[prod'];exact odd)
  rw[prod'] at cb
  exact cb
 have aVOrder:ord x (planeMap a*V)=aa-m:=by
  rw[ord_mul x (nz _ an) Ve,ord_algebraMap];dsimp only[aa,m];ring
 have bVOrder:ord x (planeMap b*V)=1+H-m:=by
  rw[ord_mul x (nz _ bn) Ve,ord_algebraMap,Hform];dsimp only[m];ring
 have ap:aa-m<0→(aa-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(aa-m) % 2=1:=by clear * - contra;omega
  have hh:=deriv a an (2*k-4) da (by rw[aVOrder];exact odd)
  rw[aVOrder] at hh;clear * - lt hh;omega
 have bp:1+H-m<0→(1+H-m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(1+H-m) % 2=1:=by clear * - contra;omega
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear * - lt hh;omega
 have bh:2≤ k→(1+H-m) % 2=1→2≤ H-m:=by
  intro hi odd
  have hh:=deriv b bn (2*k-2) db (by rw[bVOrder];exact odd)
  rw[bVOrder] at hh;clear * - hi hh;omega
 have aaNon:0≤ aa:=Int.natCast_nonneg _
 have τNon:0≤τ:=Int.natCast_nonneg _
 have θNon:0≤θ:=Int.natCast_nonneg _
 have hlo: -1≤ H:=by rw[Hform];clear * - Hform;omega
 have bounds:=determinant_node_bounds_local k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
  aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
  (fun h₁ h₂=> (unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
 have signed:min ((m+betaContactConstant k+1)/2) (θ-m)≤1+γ:=
  min_half_le pContact tri'
 have source:planeMap B.source=planeMap M*(planeMap B.e)^8+(planeMap B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg planeMap B.source_form
 have full:planeMap h=planeMap a*V^4+planeMap b*V^2 +
   planeMap a*(planeMap M)^3*(planeMap M*(planeMap B.e)^8+(planeMap B.d)^8) *
    B.R^4/(planeMap B.d)^8:=by
  simpa only [A₁,A₂,A₃,source] using sum
 have co:betaContactConstant k≤ ord x (planeMap h):=by rw[ord_algebraMap];exact c0
 have poleBound (pole:ρ<0):20*(-ρ)≤7*aa+betaNodePoleAllowance k+16*τ:=by
  have yo:0≤yₙ:=Int.natCast_nonneg _
  have wr:5*(-ord x V)+(betaWronskianConstant k-8*τ)≤ ord x (planeMap a)+ord x (planeMap b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+(betaWronskianConstant k-8*τ)≤ aa+(b.rootMultiplicity x:ℤ)-1
   clear * - Hform rContact yo orderSum;omega
  have both:=beta_original_off_numerator_pole x (planeMap a) (planeMap b) (planeMap h) V
   (planeMap M) (planeMap B.d) (planeMap B.e) B.R (betaContactConstant k) (betaWronskianConstant k-8*τ)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
  rw[ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+betaContactConstant k-3≤ aa ∨
   20*(-ρ)≤7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*(betaWronskianConstant k-8*τ) at both
  rw[← Hform] at both
  unfold betaContactConstant betaWronskianConstant at both
  unfold betaNodePoleAllowance
  split_ifs at both ⊢ with high one
  ·have:=Hhigh high;clear * - this aaNon pole both τNon;omega
  ·clear * - hlo aaNon pole both τNon;omega
  ·clear * - hlo aaNon pole both τNon;omega
 have offRoot (order0:τ=0) (pole:ρ<0):20*(-ρ)≤7*aa+betaNodePoleAllowance k:=by
  simpa only[order0,mul_zero,add_zero] using poleBound pole
 have allRoot:20*(-ρ)≤7*aa+16*τ+20:=by
  by_cases p:ρ<0
  ·have b:=poleBound p
   have h:betaNodePoleAllowance k≤20:=by unfold betaNodePoleAllowance;split_ifs<;>decide
   clear * - h b;omega
  clear * - p aaNon τNon;omega
 exact ⟨liftY,flat,jets,Ve,
  ⟨aaNon,hlo,Hhigh,τNon,srcEq,θNon,orderSum,gammaEq,
   bounds.1,bounds.2.1,bounds.2.2,signed,rContact,ap,bp,bh,unique,offRoot⟩,
  Hthree,k3Pole,allRoot⟩
theorem local_node_lower {k:ℕ} {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk:k≤3)
  (hk3_pos:k=3→a=1∧0<ρ)
  (hk3_H:k=3→2≤ H)
  (hk3_pole:k=3→a=1→0≤ m→m≤2*γ-5):
  0≤ betaNodeL k a ρ τ ∧
  (k=0→1≤ betaNodeL k a ρ τ) ∧
  (k=3→6≤ betaNodeL k a ρ τ) ∧
  (τ=0→a % 2=1→1≤ betaNodeL k a ρ τ):=by
 have ha:=B.leading_nonnegative
 have hH:=B.middle_lower
 have hτ:=B.numerator_order
 have hy:=B.source_order
 have hθ:=B.wronskian_order
 have hγ:=B.determinant_order
 have hw:=B.middle_wronskian_contact
 unfold betaNodeL betaD betaNodeIndicator
 by_cases hτ0:τ=0
 ·subst hτ0
  have hy0:yₙ=0:=by simpa using hy
  interval_cases k
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num[betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·obtain ⟨ha1,hρp⟩:=hk3_pos rfl
   omega
 ·have hτp:0<τ:=by omega
  have hy1:yₙ=1:=by rw[hy,ite_eq_left hτp]
  have halt:=B.third_term_alternative
  rw[hy1] at halt hθ
  interval_cases k
  ·norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num[betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num[betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·have hH0:0≤ H:=B.middle_high (by omega)
   norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num[betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·obtain ⟨ha1,hρp⟩:=hk3_pos rfl
   have hH2:2≤ H:=hk3_H rfl
   norm_num[betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=hk3_pole rfl ha1 hm
     omega
    ·omega
   ·omega
   ·omega
theorem local_exterior_lower {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaExteriorOrders a H ρ τ yₙ θ γ m)
  (hpole:τ=0→ρ<0→BetaExteriorPoleClass a H ρ yₙ):
  0≤ betaD a ρ τ ∧
  (τ=0→a % 2=1→1≤ betaD a ρ τ) ∧
  (0<τ→betaD a ρ τ=0→a % 2=1→ρ ≤ -2∧7≤ a∧(4∣τ→19≤ a)):=by
 have ha:=B.leading_nonnegative
 have hH:=B.middle_nonnegative
 have hτ:=B.numerator_nonnegative
 have hy:=B.source_order
 have hγ:=B.determinant_order
 have hθ:=B.wronskian_order
 have hm:=B.pole_nonnegative
 have hγ0:=B.determinant_regular
 have hp:=B.plane_pole
 have hw:=B.middle_wronskian_contact
 have halt:=B.minimum_alternative
 unfold betaD
 by_cases hτ0:τ=0
 ·subst hτ0
  refine ⟨?_, ?_,fun h=> by omega⟩
  ·by_cases hρ:ρ<0
   ·rcases hpole rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>omega
   ·omega
  ·intro _ hodd
   by_cases hρ:ρ<0
   ·rcases hpole rfl hρ with h1 | ⟨_,h2⟩ | ⟨_,h3⟩<;>omega
   ·omega
 ·have hτp:0<τ:=by omega
  have hy0:yₙ=0:=B.source_unit_at_denominator_root hτp
  rw[hy0] at hθ halt
  have hD0:0≤8*a+20*ρ-8*τ:=by
   rcases halt with h1 | h2 | h3<;>omega
  refine ⟨hD0,fun h=> by omega, ?_⟩
  intro _ heq hodd
  have hcase1:2*τ-ρ≤ m:=by
   rcases halt with h1 | h2 | h3
   ·exact h1
   ·omega
   ·omega
  have hm_eq:m=2*a+4*ρ:=by omega
  have ha_ge:m+1≤ a:=by
   by_contra! hlt
   have hne:a≠m:=by omega
   have hpar:=B.leading_parity (by omega)
   omega
  have hρ_le:ρ ≤ -2:=by omega
  have ha7:7≤ a:=by omega
  refine ⟨hρ_le,ha7, ?_⟩
  rintro ⟨q,hq⟩
  by_cases hρ6:ρ ≤ -6
  ·omega
  ·interval_cases ρ<;>omega
abbrev betaWeight (D:KerD45Data):ℤ:=(D.W_F:ℤ)-5242874
private theorem signed_degree_links {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  let kd:=mkKerD45KData S p0 m21
  1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree ∧
  ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152:=by
 have w:=native_beta_table4B_signed_degree_links data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
 dsimp only at w ⊢
 rw[natDegree_comp_X_sq,show 2*S.p.natDegree/2=S.p.natDegree by omega,← S.D1_natDegree] at w
 have qI:(q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree:=data.degree_wronskian
 have qQ:=congrArg (fun x:ℤ=> (x:ℚ)) qI
 have qL:(q.natDegree:ℚ)+2*S.D1.natDegree =
   5*(S.p.natDegree:ℚ)+(mkKerD45KData S p0 m21).K1.natDegree +
    (mkKerD45KData S p0 m21).Lam1.natDegree:=by exact_mod_cast w.1
 have rL:=congrArg (fun x:ℤ=> (x:ℚ)) w.2
 have rQ:=congrArg (fun x:ℤ=> (x:ℚ)) data.degree_rootK
 push_cast at qQ rL rQ
 exact ⟨by linarith only[qQ,qL],by linarith only[rQ,rL]⟩
theorem beta_scalar_U_bound {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  8*((D.gj 2).natDegree:ℤ)+20*spatialDegree data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)≤8*betaWeight D-24 ∧
  ((D.gj 2).natDegree:ℤ)≤ betaWeight D:=by
 let kd:=mkKerD45KData S p0 m21
 obtain ⟨hlink1,hlink2⟩:=signed_degree_links data G p0 m21
 have hcsInt:=data.degree_coefficient_source G.middle
 have hcsQ:((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree-2097152 =
   2*(betaFirstDegree data:ℚ)+data.source.natDegree:=by
  have:=congrArg (fun x:ℤ=> (x:ℚ)) hcsInt
  push_cast at this
  exact this
 have hg1Q:((D.gj 1).natDegree:ℚ)=2*(kd.K1.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.natDegree_g1_eq
 have hResY_eqQ:(D.ResY.natDegree:ℚ) =
   4*(S.D1.natDegree:ℚ)+8*(kd.Lam1.natDegree:ℚ) +
    10*(kd.M0s.natDegree:ℚ)+kd.g2t.natDegree:=by
  exact_mod_cast kd.natDegree_ResY_eq
 have h5:5*wY≤ D.W_F+1:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  norm_num[wY]
  omega
 have h20:20*wY≤8*D.W_F:=by
  norm_num[wY] at h5 ⊢
  omega
 have hResY_hiZ:(D.ResY.natDegree:ℤ)≤8*(D.W_F:ℤ)-20*(wY:ℤ)+4+((D.gj 2).natDegree:ℤ):=by
  have h:=(Nat.cast_le (α:=ℤ)).mpr D.natDegree_ResY_le_col1
  simp only[Nat.cast_add,Nat.cast_sub h20,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h
 have hResY_hiQ:(D.ResY.natDegree:ℚ)≤8*(D.W_F:ℚ)-20971500+4+((D.gj 2).natDegree:ℚ):=by
  have:=(Int.cast_le (R:=ℚ)).mpr hResY_hiZ
  push_cast [show wY=1048575 by rfl] at this
  exact this
 have hUQ:8*((D.gj 2).natDegree:ℚ)+20*(spatialDegree data.R:ℚ) +
   (data.source.natDegree:ℚ)-8*(data.e.natDegree:ℚ) ≤
   8*((D.W_F:ℚ)-5242874)-24:=by
  change 1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree at hlink1
  change ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152 at hlink2
  linarith only[hlink1,hlink2,hcsQ,hg1Q,hResY_eqQ,hResY_hiQ]
 have hU:8*((D.gj 2).natDegree:ℤ)+20*spatialDegree data.R +
   (data.source.natDegree:ℤ)-8*(data.e.natDegree:ℤ)≤8*betaWeight D-24:=by
  unfold betaWeight
  exact_mod_cast hUQ
 have hα:((D.gj 2).natDegree:ℤ)≤ betaWeight D:=by
  have h:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1-5*1048575 at h
  unfold betaWeight
  have hlo:5242875≤ D.W_F+1:=D.hWF_lo
  omega
 exact ⟨hU,hα⟩
noncomputable def betaPlaceSet {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r):Finset L:=
 (Finset.univ:Finset I).map nativeDomainEmbedding ∪
 betaRoots data ∪
 ((D.gj 2).map jK).roots.toFinset ∪
 ((data.source.map jK).roots.toFinset ∪ (q.map jK).roots.toFinset) ∪
 (ratModel (extend jK data.R)).num.roots.toFinset ∪
 (ratModel (extend jK data.R)).denom.roots.toFinset
theorem betaPlaceSet_sums {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r):
  let s:=betaPlaceSet data
  (∑ x∈s,leadingOrder D x)=((D.gj 2).natDegree:ℤ) ∧
  (∑ x∈s,ROrder data x)=spatialDegree data.R ∧
  (∑ x∈s,tauOrder data x)=262144+(data.e.natDegree:ℤ) ∧
  (∑ x∈s,sourceOrder data x)≤(data.source.natDegree:ℤ) ∧
  (∑ x∈s,leadingOrder D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
 intro s
 have hlead_sub:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
 have hbeta_sub:betaRoots data ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hnum_sub:(ratModel (extend jK data.R)).num.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inr hx)
 have hden_sub:(ratModel (extend jK data.R)).denom.roots.toFinset ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inr hx
 have hsum_a:(∑ x∈s,leadingOrder D x)=((D.gj 2).natDegree:ℤ):=by
  have h:=sum_multiplicities_eq_degree ((D.gj 2).map jK) s hlead_sub
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[leadingOrder,← Nat.cast_sum]
  exact_mod_cast h
 have hsum_r:(∑ x∈s,ROrder data x)=spatialDegree data.R:=by
  have h:=sum_ord_eq_intDegree (extend jK data.R) s hnum_sub hden_sub
  change (∑ x∈s,ROrder data x)=spatialDegree (extend jK data.R) at h
  rw[spatialDegree_extend jK _ data.R_ne] at h
  exact h
 have hsum_τ:(∑ x∈s,tauOrder data x)=262144+(data.e.natDegree:ℤ):=by
  have hsub: ∑ x∈betaRoots data,tauOrder data x = ∑ x∈s,tauOrder data x:=by
   apply Finset.sum_subset hbeta_sub
   intro x _ hnb
   have h0: ¬ 0<tauOrder data x:=fun hp=> hnb ((mem_betaRoots data x).mpr hp)
   have hnn:0≤ tauOrder data x:=by unfold tauOrder;exact Int.natCast_nonneg _
   omega
  rw[← hsub,tau_exact_degree data]
  exact_mod_cast data.degree_d
 have hsum_y:(∑ x∈s,sourceOrder data x)≤(data.source.natDegree:ℤ):=by
  have h:=sum_multiplicities_le_degree (data.source.map jK) s
  rw[natDegree_map_eq_of_injective (jK).injective] at h
  simp only[sourceOrder,← Nat.cast_sum]
  exact_mod_cast h
 have hsum_o:(∑ x∈s,leadingOrder D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero s hlead_sub
  have hcast: ∀ x:L,leadingOrder D x % 2=(((((D.gj 2).map jK).rootMultiplicity x % 2:ℕ):ℤ)):=by
   intro x
   unfold leadingOrder
   exact (Int.natCast_emod _ 2).symm
  simp_rw[hcast]
  rw[← Nat.cast_sum,← h]
 exact ⟨hsum_a,hsum_r,hsum_τ,hsum_y,hsum_o⟩
theorem node_source_mapped {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):
  sourceOrder data (nativeDomainEmbedding i)=(data.source.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold sourceOrder
 rw[show nativeDomainEmbedding i=jK (BinaryIRSProfile.domain i) from rfl,
  ← eq_rootMultiplicity_map (jK).injective]
theorem derivative_excess_int {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data):
  8*(∑ x∈betaPlaceSet data,max 0 (tauOrder data x-(F.order:ℤ))) ≤
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have hbeta_sub:betaRoots data ⊆ betaPlaceSet data:=by
  intro x hx
  simp only[betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hsum_eq:(∑ x∈betaPlaceSet data,max 0 (tauOrder data x-(F.order:ℤ))) =
   ∑ x∈betaRoots data,(tauOrder data x-(F.order:ℤ)):=by
  rw[← Finset.sum_subset hbeta_sub]
  ·apply Finset.sum_congr rfl
   intro x hx
   have hpos:0<tauOrder data x:=(mem_betaRoots data x).mp hx
   rcases F.order_divides x with ⟨q,hq⟩
   have hHpos:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
   have hq1:1≤ q:=by nlinarith
   have hge:(F.order:ℤ)≤ tauOrder data x:=by nlinarith
   exact max_eq_right (by omega)
  ·intro x _ hnb
   have h0: ¬ 0<tauOrder data x:=fun hp=> hnb ((mem_betaRoots data x).mpr hp)
   have hnn:0≤ tauOrder data x:=by unfold tauOrder;exact Int.natCast_nonneg _
   have hHpos:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
   exact max_eq_left (by omega)
 rw[hsum_eq]
 have hbud:=F.derivative_excess_budget
 have hHpos:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.order_pos
 have hHne:(F.order:ℚ)≠0:=ne_of_gt hHpos
 have h8H:(0:ℚ)<8*(F.order:ℚ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hbud h8H.le
 have hlhs:8*(F.order:ℚ)*(∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1)) =
   8*(∑ x∈betaRoots data,((tauOrder data x:ℚ)-(F.order:ℚ))):=by
  rw[mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  field_simp[hHne]
 have hrhs:8*(F.order:ℚ) *
   ((data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ))) =
   8*(data.e.natDegree:ℚ)+(data.source.natDegree:ℚ):=by
  field_simp[hHne]
 rw[hlhs,hrhs] at hmul
 have hcast:(8*(∑ x∈betaRoots data,(tauOrder data x-(F.order:ℤ))):ℚ) ≤
   (8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):ℚ):=by
  push_cast
  exact hmul
 exact_mod_cast hcast
theorem middle_sum40 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (cap: ∀ i,D.k i≤3):
  (∑ x∈betaPlaceSet data,middleOrder D x)≤ betaWeight D-2:=by
 let s:=betaPlaceSet data
 have eq (x:L):2*(((q.map jK).rootMultiplicity x):ℤ) =
   leadingOrder D x+middleOrder D x-sourceOrder data x+8*tauOrder data x:=by
  rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=> (cap i).trans (by decide)) x with
   ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
  ·exact row.wronskian_order
  ·exact row.wronskian_order
 have sum:=Finset.sum_congr (rfl:s=s) (fun x _=> eq x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ← Finset.mul_sum,← Finset.mul_sum] at sum
 have deg:=sum_multiplicities_le_degree (q.map jK) s
 rw[natDegree_map_eq_of_injective (jK).injective] at deg
 have bound:(∑ x∈s,(((q.map jK).rootMultiplicity x):ℤ))≤ q.natDegree:=by exact_mod_cast deg
 have wr:(q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree:=data.degree_wronskian
 unfold betaFirstDegree at wr
 have cs:=data.degree_coefficient_source G.middle
 obtain ⟨hsa,_,hsτ,hsy,_⟩:=betaPlaceSet_sums data
 have e:=D.natDegree_gj_le 1
 change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
 have w0:5242874≤ D.W_F:=by have h:=D.hWF_lo;change 5242875≤ D.W_F+1 at h;omega
 unfold s at sum bound
 unfold betaWeight
 have hi:((D.gj 1).natDegree:ℤ)+2≤(D.W_F:ℤ)-5242874+2097152:=by omega
 linarith only[sum,bound,wr,cs,hsa,hsτ,hsy,hi]
theorem high_order42 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2):
  (8:ℤ)∣(F.order:ℤ):=by
 have hh:8∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 3≤ F.j by omega)
 exact_mod_cast hh
theorem tall_order43 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2) (n:F.j≠3):
  (16:ℤ)∣(F.order:ℤ):=by
 have hh:16∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 4≤ F.j by omega)
 exact_mod_cast hh
theorem tall_order44 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2) (n:F.j≠3) (m:F.j≠4):
  (32:ℤ)∣(F.order:ℤ):=by
 have hh:32∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 5≤ F.j by omega)
 exact_mod_cast hh
theorem locator_simple44 (i:I):
  Ndom≠0∧Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (locator_root i)
 exact ⟨nn,by omega⟩
theorem middle_mult44 {D:KerD45Data} (i:I) (bn:D.gj 1≠0)
  (hi:1≤ ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)):
  2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
 obtain ⟨mn,ms⟩:=locator_simple44 i
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 rw[ord_div _ (nz _ bn) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one] at hi
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end
end UnitBetaBase60

section UnitGroupOfLarge0X42Profiles6430
section
section
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402LocalMoments B6402DimensionBudget
open B6407TotalDegree B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 6825 else if k=1 then 5089 else if k=2 then 3353 else 1778
def sourceWeight (t v:ℕ):ℕ:=10453006255+322*v-1736*t
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
def shortBand (WF:ℕ) (k:I→ℕ):Prop:=
 WF<5556654∧1000*(WF-5242874)+1306*(2*orderCount k 0+orderCount k 1)≤313650000+1197*orderCount k 3
theorem sourceWeight_cast (t v:ℕ) (ht:t≤629145):
  (sourceWeight t v:ℤ)=10453006255-1736*(t:ℤ)+322*(v:ℤ):=by
 unfold sourceWeight
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private theorem moments_eq_affineMoments (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (affineMomentAt w s n d 0,affineMomentAt w s n d 1,
     affineMomentAt w s n d 3,affineMomentAt w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:diagonalChargeSum w s n d=gradeCharge w s d:=by
   simp[diagonalChargeSum,diagonalIndexSum,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,affineMomentAt,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 ext<;>assumption
private theorem source_rank0:
  rankKerD 6825 1734=71408412095∧localMoment 6825 1734=367999642864960:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
  rankKerD 5089 1734=38142620235∧localMoment 5089 1734=152782302109480:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
  rankKerD 3353 1734=15331339799∧localMoment 3353 1734=43970978627472:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
  rankKerD 1778 1734=3680735624∧localMoment 1778 1734=6878404352247:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
  rankKerD 6825 1733=71372156684∧localMoment 6825 1733=367786821741526:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
  rankKerD 5088 1733=38107897988∧localMoment 5088 1733=152603790874495:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
  rankKerD 3351 1733=15304164215∧localMoment 3351 1733=43867061623912:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
  rankKerD 1775 1733=3665178059∧localMoment 1775 1733=6840957074176:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regular_source_rank:
  rankKerD 3534 1734=17221521170∧localMoment 3534 1734=51418279404975:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regular_cofactor_rank:
  rankKerD 3532 1733=17192157658∧localMoment 3532 1733=51301427568007:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def costAt (q T H d k:ℕ):ℤ:=
 (rankKerD d 1734:ℤ)*((T:ℤ)+1)-q*localMoment d 1734 -
  ((rankKerD (d-k) 1733:ℤ)*((T:ℤ)-H+1)-q*localMoment (d-k) 1733)
private def localCost (q T H k:ℕ):ℤ:=costAt q T H (depth k) k
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem grouped_cost (q T H:ℕ) (k:I→ℕ) (cap: ∀ i,k i≤3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private theorem source_early:
  affineMoments 1048575 1734 9965 1735 =
   ![1505980,1740912880,0,1825476852689560,2374489016135945170,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_full:
  affineMoments 1048575 1734 9965 9965 =
   ![15780915,85242147220,0,89382771277954120,599028316978747898185,0,0,0]:=by
 apply extendPairReceipt 1048575 1734 9965 1735 4115 0 1734 0 1735 0 0 (by decide) _ _ source_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_moments:
  moments 1048575 1734 9965 =
   (15780915,85242147220,89382771277954120,599028316978747898185):=by
 rw[moments_eq_affineMoments,source_full];rfl
private theorem cofactor_early:
  affineMoments 1048575 1733 9960 1734 =
   ![1504245,1737904390,0,1822322226792055,2369018894829671500,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_full:
  affineMoments 1048575 1733 9960 9960 =
   ![15764016,85107657598,0,89241748844342998,597782362280926150285,0,0,0]:=by
 apply extendPairReceipt 1048575 1733 9960 1734 4113 0 1733 0 1734 0 0 (by decide) _ _ cofactor_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_moments:
  moments 1048575 1733 9960 =
   (15764016,85107657598,89241748844342998,597782362280926150285):=by
 rw[moments_eq_affineMoments,cofactor_full];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*15780915-q*85242147220) -
  (((T:ℤ)+1)*89382771277954120-q*599028316978747898185)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*15764016-q*85107657598) -
  (((T:ℤ)-H+1)*89241748844342998-q*597782362280926150285)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=38000000*q
 sourceDimension q T (W+538812384)-cofactorDimension q T H (W+538812384) WF -
  2*(groupedCost q T H n₀ n₁ v+1488432*
   (costAt q T H 3534 2-localCost q T H 2+870791*((T:ℤ)+1734*H+1)))
private theorem short_end65 {t x y v : ℕ}
  (short : 1000*t+1306*(2*x+y) ≤ 313650000+1197*v)
  (room : 314341+2*v ≤ t+4*x+2*y) : t ≤ 312349 := by
 have cross : 347*t + 109*v ≤ 108385327 := by omega
 omega
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (tHigh:t≤312349) (lower:0≤ t) (short:1000*t+1306*(2*n₀+n₁)≤313650000+1197*v)
  (gap:314341+2*v≤ t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (10453006255-1736*(t:ℤ)+322*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hhigh:(t:ℤ)≤312349:=by exact_mod_cast tHigh
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:314341+2*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have sh:1000*(t:ℤ)+1306*(2*(n₀:ℤ)+(n₁:ℤ))≤313650000+1197*(v:ℤ):=by exact_mod_cast short
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,costAt,depth,
   regular_source_rank.1,regular_source_rank.2,regular_cofactor_rank.1,regular_cofactor_rank.2,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hhigh,hg,hn₀,hn₁,hv,sh]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (tHigh:t≤312349) (lower:0≤ t) (short:1000*t+1306*(2*n₀+n₁)≤313650000+1197*v)
  (gap:314341+2*v≤ t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using endpoint_positive q hq false t n₀ n₁ v tHigh lower short gap
 have p1:0<M (42*q):=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   endpoint_positive q hq true t n₀ n₁ v tHigh lower short gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost costAt
  push_cast
  ring
 have h₀:0≤42*(q:ℤ)-H:=by clear * - height;omega
 have h₁:0≤(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by clear * - hq;omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by clear * - height h₀ hp;omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem source_linear (W q T:ℕ) (hW:1048575*9964≤ W) (r:q*9964≤ T+1):
  (linearDimension 1048575 W 1734 q T 9964 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 1734 q T 9964 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤ W) (hT:H≤ T)
  (hW:1048575*9959≤ W-WF) (r:q*9959≤ T-H+1):
  (linearDimension 1048575 (W-WF) 1733 q (T-H) 9959 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 1733 q (T-H) 9959 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (short:1000*(WF-5242874)+1306*(2*orderCount k 0+orderCount k 1)≤313650000+1197*orderCount k 3)
  (gap:314341+2*orderCount k 3≤ WF-5242874+4*orderCount k 0+2*orderCount k 1)
  (R:Finset I) (size:R.card=1488432) (reg:∀ i∈R,k i=2):
  let W:=sourceWeight (WF-5242874) (orderCount k 3)+538812384
  let T:=38000000*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 181 else 0)
  (∑ i,Fintype.card (Seeds (m i) 1734 q T)) +
    1488432*(870791*(T+1734*H+1)) +
    Fintype.card (TotalSlots wY (W-WF) 1733 q (T-H) 9959) <
   Fintype.card (TotalSlots wY W 1734 q T 9964) +
    ∑ i,Fintype.card (Seeds (m i-k i) 1733 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3)+538812384
 let T:=38000000*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 181 else 0)
 change (∑ i,Fintype.card (Seeds (m i) 1734 q T)) +
   1488432*(870791*(T+1734*H+1)) +
   Fintype.card (TotalSlots wY (W-WF) 1733 q (T-H) 9959) <
  Fintype.card (TotalSlots wY W 1734 q T 9964) +
   ∑ i,Fintype.card (Seeds (m i-k i) 1733 q (T-H))
 have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have tight := short_end65 short gap
 have hsW:1048575*9964≤ W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*9959≤ W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤ W:=by omega
 have hsT:q*9964≤ T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*9959≤ T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   costAt q T H (m i) (k i) =
    (Fintype.card (Seeds (m i) 1734 q T):ℤ) -
     Fintype.card (Seeds (m i-k i) 1733 q (T-H)):=by
  have hd:m i≤7006:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have hrs:q*(1734+2*m i)≤T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1733+2*(m i-k i))≤T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=seeds_exact _ _ _ _ hrs
  have b:=seeds_exact _ _ _ _ hrc
  unfold costAt
  zify [hT] at a b
  linarith only[a,b]
 have shift (i:I):costAt q T H (m i) (k i)=localCost q T H (k i)+
    (if i∈R then costAt q T H 3534 2-localCost q T H 2 else 0):=by
  by_cases hi:i∈R
  ·unfold m
   rw[if_pos hi,if_pos hi,reg i hi,add_comm (localCost _ _ _ _),sub_add_cancel]
   rfl
  ·simp only[m,if_neg hi,add_zero,localCost]
 have grouped:(∑ i,costAt q T H (m i) (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1488432*(costAt q T H 3534 2-localCost q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,grouped_cost q T H k cap]
 have low:=(linearDimension_bounds 1048575 W 1734 q T 9964 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 1733 q (T-H) 9959 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) tight (by omega) short gap
 rw[Nat.sub_add_cancel lo] at hp
 have hlin:(linearDimension 1048575 (W-WF) 1733 q (T-H) 9959 2:ℤ) +
   2*((∑ i,costAt q T H (m i) (k i))+((1488432*(870791*(T+1734*H+1)):ℕ):ℤ)) <
   (linearDimension 1048575 W 1734 q T 9964 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,grouped]
  unfold margin at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (m i) 1734 q T)) +
   1488432*(870791*(T+1734*H+1)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 1733 q (T-H) 9959) <
  Fintype.card (TotalSlots 1048575 W 1734 q T 9964) +
   ∑ i,Fintype.card (Seeds (m i-k i) 1733 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42
open B6401Params (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (G_val)
open B6402ResidualGap (charge)
open B6407MixedGradedShear (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem sum_indicator (k:I→ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem third_filter (k:I→ℕ) (Az:Finset I) (forced: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem gap_eq_charge (WF:ℕ) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤ k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤ k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem profile_room (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477380≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:76501≤ G_val WF k Az):
  314341+2*orderCount k 3≤ WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   sum_indicator,third_filter k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[gap_eq_charge,hsum] at gap
 omega
theorem fit_load (WF:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477380≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:76501≤ G_val WF k Az):
  sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   11914-1736*charge (k i)+(if k i=3 then 322 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   11914*(Az.card:ℤ)-1736*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_indicator,third_filter k Az forced,orderCount]
  ring
 have hW:=sourceWeight_cast (WF-5242874) (orderCount k 3) (by omega)
 rw[gap_eq_charge] at gap
 omega
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 1734≤ ord i):
  11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):11914+(-2:ℤ)*charge (k i)+(if k i=3 then 322 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1734:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  sum_indicator,third_filter k Az forced] at h
 rw[orderCount,mul_comm 11914 (Az.card:ℤ),mul_comm 322]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v≤86240)
  (hW:W≤ sourceWeight (WF-5242874) v+1734*(WF-(wY-1))):
  W≤17753691735:=by
 change W≤ sourceWeight (WF-5242874) v+1734*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤ sourceWeight (WF-5242874) (orderCount k 3)+1734*(WF-(wY-1)))
  (bounded:76501≤G_val WF k Az)
  (hord:11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(5957:ℤ)*((Az.card:ℤ)-1477380) ≤
   132652733:=by
 have hg:=bounded
 rw[gap_eq_charge] at hg
 have hWs:=sourceWeight_cast (WF-5242874) (orderCount k 3) (by omega)
 change W≤_+1734*(WF-1048574) at hW
 omega
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end
end UnitGroupOfLarge0X42Profiles6430
