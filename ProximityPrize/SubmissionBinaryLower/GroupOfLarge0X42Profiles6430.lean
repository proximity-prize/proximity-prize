import ProximityPrize.SubmissionBinaryLower.BetaSecond54
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelNativeFrobenius
import ProximityPrize.SubmissionBinaryLower.BetaTall52
set_option autoImplicit false
set_option Elab.async false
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
/-! ### Section 1: Strengthened `k = 3` node orders from raw `cp` / `cr` contacts -/
private theorem determinant_node_bounds_local (k:ℕ) (a H ρ τ yₙ θ γ m p:ℤ)
  (an:0≤ a) (Hn: -1≤ H) (Hhigh:2≤ k→0≤ H) (τn:0≤τ)
  (yn:yₙ=(if 0<τ then 1 else 0)) (det:γ=a+2*ρ)
  (p_lower:m+betaContactConstant k≤2*p)
  (w_lower:5*m+betaWronskianConstant k≤2*θ)
  (tri:min (θ - m) p≤1+γ)
  (unique:a+3+yₙ+4*ρ - 8*τ<a - 4*m →
   a+3+yₙ+4*ρ - 8*τ<1+H - 2*m →
   betaContactConstant k≤ a+3+yₙ+4*ρ - 8*τ):
  (1≤ k→0≤γ) ∧ -1≤γ∧(0≤ m→m≤2*γ+2 - betaContactConstant k):=by
 have e:betaContactConstant k≤ betaWronskianConstant k:=by
  simp only [betaContactConstant,betaWronskianConstant]
  split_ifs<;>omega
 have nonneg_m (hm:0≤ m):m≤2*γ+2 - betaContactConstant k:=by omega
 have neg_m (hm:m<0):betaContactConstant k≤ a+3+yₙ+4*ρ - 8*τ:=by
  have cA:betaContactConstant k≤ a - 4*m:=by
   unfold betaContactConstant
   split_ifs<;>omega
  have cB:betaContactConstant k≤1+H - 2*m:=by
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
private theorem min_half_le {m c p θ γ:ℤ} (hp:m+c≤2*p) (ht:min (θ - m) p≤1+γ):
  min ((m+c+1)/2) (θ - m)≤1+γ:=by
 omega
/-- Strengthened local node orders attached to genuine flat beta data.
Retains the raw `cp, cr` bounds from `native_mixed_wronskian_contacts` with the
same flat lift `liftY`, giving `2 ≤ H` and `m ≤ 2 * γ - 5` when `k = 3`, `a = 1`, `0 ≤ m`. -/
theorem native_beta_node_orders_k3 {D:KerD45Data} {S:KerD45Syzygy D}
  {p q r:Fld[X]} (B:NativeFlatBetaData S p q r) (i:I) (small:D.k i≤4)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:Fld[X],liftY.derivative=0∧(X - C x)^8∣liftY - C (D.y i) ∧
   planeValue S+planeMap liftY≠0 ∧
   BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x)
    (ord x (planeMap (D.gj 1)/planeMap Ndom))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
    (q.rootMultiplicity x) (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) ∧
   (D.k i=3→2≤ ord x (planeMap (D.gj 1)/planeMap Ndom)) ∧
   (D.k i=3→((D.gj 2).rootMultiplicity x:ℤ)=1 →
    0 ≤ -ord x (planeValue S+planeMap liftY) →
    -ord x (planeValue S+planeMap liftY)≤2*ord x B.rootK - 5):=by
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
 have mder:M.derivative≠0:=by rw [md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=> mder (by rw [y,derivative_zero])
 have mOrder:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (locator_root i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
  rw [md,rootMultiplicity_C] at u
  change 0<M.rootMultiplicity x at h
  clear * - u h;omega
 have ordM:ord x (planeMap M)=1:=by rw [ord_algebraMap,mOrder,Nat.cast_one]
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
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  simp [eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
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
  simp only [map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap liftY=_
  field_simp
 have un:U≠0:=fun y=> Ve (by rw [Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=native_mixed_wronskian_contacts S i small p q r liftY flat jets un p2 q2 r2 pn rn
 let m:= -ord x V
 let aa:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (planeMap b/planeMap M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let yₙ:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.rootK
 have Hform:H=(b.rootMultiplicity x:ℤ) - 1:=by
  unfold H
  rw [ord_fraction x bn mn,mOrder,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (native_middle_contact (D:=D) i)
 change 2*k - 1≤ h.rootMultiplicity x at hC
 change 2*k - 3≤ b.rootMultiplicity x at hB
 have Hhigh:2≤ k→0≤ H:=by rw [Hform];clear * - hB;omega
 have Hthree:k=3→2≤ H:=by rw [Hform];clear * - hB;omega
 have c0:betaContactConstant k≤(h.rootMultiplicity x:ℤ):=by
  unfold betaContactConstant
  clear * - hC;split_ifs<;>omega
 have rform:planeMap rr=planeMap q*V^2:=by
  simp only [rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw [B.centre]
  dsimp only [v]
  ring
 have ordR:=congrArg (ord x) rform
 rw [ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap] at ordR
 have ordR':(rr.rootMultiplicity x:ℤ)=θ - 2*m:=by
  rw [ordR]
  dsimp only [θ,m]
  ring
 have cp':min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ) - 4)) ≤
   2*(P.rootMultiplicity x:ℤ) - m:=by
  change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ) - 4)) ≤
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only [m];clear * - cp;omega
 have cr':min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ) - 2))≤2*θ - 5*m:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ) - 2)) ≤
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw [ordR'] at cr
  dsimp only [m] at cr ⊢
  clear * - cr;omega
 have pContact:m+betaContactConstant k≤2*(P.rootMultiplicity x:ℤ):=by
  unfold betaContactConstant
  clear * - cp' hC;split_ifs<;>omega
 have rContact:5*m+betaWronskianConstant k≤2*θ:=by
  unfold betaWronskianConstant
  clear * - cr' hC hB;split_ifs<;>omega
 have shiftDet:(planeMap P)^2+planeMap q*planeMap rr=(planeMap M)^2*B.rootK^2:=by
  simp only [P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.determinant +
   CharTwo.two_eq_zero (R:=E)*(planeMap q)^2*(planeMap liftY)^2
 have knLine:planeMap q*V+planeMap P=planeMap M*B.rootK:=by
  rw [rform] at shiftDet
  have eq:(planeMap q*V+planeMap P)^2=(planeMap M*B.rootK)^2:=by
   rw [add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination shiftDet
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=> z.trans (CharTwo.neg_eq _))
 have tri:=(ord_triangle_of_add x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
 rw [ord_mul _ (nz _ qn) Ve,ord_mul _ (nz _ mn) B.rootK_ne,ordM,
  ord_algebraMap,ord_algebraMap] at tri
 have tri':min (θ - m) (P.rootMultiplicity x:ℤ)≤1+γ:=by
  dsimp only [θ,m,γ]
  clear * - tri;omega
 have k3Pole:k=3→aa=1→0≤ m→m≤2*γ - 5:=by
  intro hk ha hm
  have hC5:(5:ℤ)≤(h.rootMultiplicity x:ℤ):=by clear * - hk hC;omega
  have hB3:(3:ℤ)≤(b.rootMultiplicity x:ℤ):=by clear * - hk hB;omega
  have hp7:m+7≤2*(P.rootMultiplicity x:ℤ):=by clear * - cp' hC5 ha hk;omega
  have hr9:5*m+9≤2*θ:=by clear * - cr' hB3 hC5 hk;omega
  clear * - tri' hp7 hr9 hm;omega
 obtain ⟨gc,gc4,rootForm⟩:=B.rootK_form
 have gcne:gc≠0:=fun z=> lc (by rw [← gc4,z,zero_pow (by decide)])
 have gammaEq:γ=aa+2*ρ:=by
  unfold γ
  rw [rootForm,
   ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
   ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
   ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,
   ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only [aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have srcEq:yₙ=(if 0<τ then 1 else 0):=by
  have cl:=beta_source_root_classification M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  by_cases hd:B.d.eval x=0
  ·have pos:=(rootMultiplicity_pos B.d_ne).mpr hd
   have vv:=((cl.1 hd).2.2 (locator_root i))
   have tpos:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast pos
   have y₁:yₙ=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw [vv,Nat.cast_one]
   rw [y₁,ite_eq_left tpos]
  ·have ev:B.source.eval x≠0:=by
    rw [B.source_form,eval_add,eval_mul,eval_pow,eval_pow,locator_root i,zero_mul,zero_add]
    exact pow_ne_zero 8 hd
   have t0:τ=0:=by
    change ((B.d.rootMultiplicity x):ℤ)=0;rw [rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have y₀:yₙ=0:=by
    change ((B.source.rootMultiplicity x):ℤ)=0;rw [rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw [y₀,ite_eq_right (by clear * - t0;omega)]
 have srcNe:B.source≠0:=by
  intro z
  have d:=B.source_derivative
  rw [z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
 let f₁:=rationalOdd (nativeBetaCoefficient D)/(planeMap B.e)^4
 have f₁n:f₁≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
 have f₁ord:=congrArg (ord x) B.wronskian_form
 change ord x (planeMap q)=ord x (f₁*(planeMap B.d)^4) at f₁ord
 rw [ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)),ord_pow _ (nz _ B.d_ne),
  ord_algebraMap,ord_algebraMap] at f₁ord
 have fb:nativeBetaCoefficient D=planeMap a*(planeMap b/planeMap M):=by
  unfold nativeBetaCoefficient a b M
  rw [map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form
 change ord x (planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D) =
  ord x (f₁^2*planeMap B.source) at ff
 rw [fb,ord_mul _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
  ord_mul _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),ord_mul _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
  ord_pow _ f₁n,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
 have orderSum:2*θ=aa+H - yₙ+8*τ:=by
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
  simp only [hf,map_add,map_mul,map_pow]
  rw [B.quartic_value]
  unfold A₁ A₂ A₃
  rw [show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
   show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
  dsimp only [a,b,M,v]
  ring
 have aone:ord x A₁=aa - 4*m:=by
  unfold A₁
  rw [ord_mul _ (nz _ an) (pow_ne_zero 4 Ve),ord_pow _ Ve,ord_algebraMap]
  dsimp only [aa,m]
  ring
 have atwo:ord x A₂=1+H - 2*m:=by
  unfold A₂
  rw [ord_mul _ (nz _ bn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap,Hform]
  dsimp only [m]
  ring
 have athree:ord x A₃=aa+3+yₙ+4*ρ - 8*τ:=by
  unfold A₃
  rw [ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
    (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne)),
   ord_mul _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
    (pow_ne_zero 4 B.R_ne),
   ord_mul _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
   ord_mul _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),
   ord_pow _ (nz _ mn),ord_pow _ B.R_ne,ord_pow _ (nz _ B.d_ne),
   ordM,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  dsimp only [aa,yₙ,ρ,τ]
  ring
 have low (u:ℤ) (low:betaUniqueMinimum u (aa - 4*m) (1+H - 2*m) (aa+3+yₙ+4*ρ - 8*τ)):
   ord x (planeMap h)=u:=by
  rw [← aone,← atwo,← athree] at low
  rcases low with ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩ | ⟨rfl,e₁,e₂⟩
  ·rw [sum,ord_sum_three_unique_least x A₁n A₂n A₃n e₁ e₂]
  ·rw [sum,add_comm A₁ A₂,ord_sum_three_unique_least x A₂n A₁n A₃n e₁ e₂]
  ·rw [sum,show A₁+A₂+A₃=A₃+A₁+A₂ by ring,ord_sum_three_unique_least x A₃n A₁n A₂n e₁ e₂]
 have deriv (P:Fld[X]) (Pn:P≠0) (n:ℕ) (divides:(X - C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (planeMap P*V)) % 2=1):(n:ℤ)≤ ord x (planeMap P*V) - 1:=by
  have der:=rational_derivative_odd_order x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:planeMap P*V=planeMap (P*U)/planeMap δ:=by rw [Vq,map_mul,mul_div_assoc]
  rw [f] at der ⊢
  have cb:=rational_derivative_contact_of_dvd x (P*U) δ dn (derivative_comp_square _) n divides
  exact cb.elim (fun z=> (der.1 z).elim) (fun le=> by rw [der.2] at le;exact le)
 obtain ⟨dc,db,da⟩:=native_derivative_contacts_of_flat_lift S i small liftY flat jets
 have unique (u:ℤ) (least:betaUniqueMinimum u (aa - 4*m) (1+H - 2*m) (aa+3+yₙ+4*ρ - 8*τ)):
   betaContactConstant k≤ u∧((u - m) % 2=1→(betaDerivativeConstant k:ℤ)≤ u - m - 1):=by
  have mu:=low u least
  refine ⟨by rw [ord_algebraMap] at mu;clear * - mu c0;omega, ?_⟩
  intro odd
  have prod:=ord_mul x (nz _ hn) Ve
  rw [mu] at prod
  have prod':ord x (planeMap h*V)=u - m:=by
   rw [prod];dsimp only [m];ring
  have nle:betaDerivativeConstant k≤2*k:=by unfold betaDerivativeConstant;clear * - k;split_ifs<;>omega
  have cb:=deriv h hn (betaDerivativeConstant k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw [prod'];exact odd)
  rw [prod'] at cb
  exact cb
 have aVOrder:ord x (planeMap a*V)=aa - m:=by
  rw [ord_mul x (nz _ an) Ve,ord_algebraMap];dsimp only [aa,m];ring
 have bVOrder:ord x (planeMap b*V)=1+H - m:=by
  rw [ord_mul x (nz _ bn) Ve,ord_algebraMap,Hform];dsimp only [m];ring
 have ap:aa - m<0→(aa - m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(aa - m) % 2=1:=by clear * - contra;omega
  have hh:=deriv a an (2*k - 4) da (by rw [aVOrder];exact odd)
  rw [aVOrder] at hh;clear * - lt hh;omega
 have bp:1+H - m<0→(1+H - m) % 2=0:=by
  intro lt;by_contra! contra
  have odd:(1+H - m) % 2=1:=by clear * - contra;omega
  have hh:=deriv b bn (2*k - 2) db (by rw [bVOrder];exact odd)
  rw [bVOrder] at hh;clear * - lt hh;omega
 have bh:2≤ k→(1+H - m) % 2=1→2≤ H - m:=by
  intro hi odd
  have hh:=deriv b bn (2*k - 2) db (by rw [bVOrder];exact odd)
  rw [bVOrder] at hh;clear * - hi hh;omega
 have aaNon:0≤ aa:=Int.natCast_nonneg _
 have τNon:0≤τ:=Int.natCast_nonneg _
 have θNon:0≤θ:=Int.natCast_nonneg _
 have hlo: -1≤ H:=by rw [Hform];clear * - Hform;omega
 have bounds:=determinant_node_bounds_local k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
  aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
  (fun h₁ h₂=> (unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
 have signed:min ((m+betaContactConstant k+1)/2) (θ - m)≤1+γ:=
  min_half_le pContact tri'
 have source:planeMap B.source=planeMap M*(planeMap B.e)^8+(planeMap B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg planeMap B.source_form
 have full:planeMap h=planeMap a*V^4+planeMap b*V^2 +
   planeMap a*(planeMap M)^3*(planeMap M*(planeMap B.e)^8+(planeMap B.d)^8) *
    B.R^4/(planeMap B.d)^8:=by
  simpa only [A₁,A₂,A₃,source] using sum
 have co:betaContactConstant k≤ ord x (planeMap h):=by rw [ord_algebraMap];exact c0
 have offRoot (order0:τ=0) (pole:ρ<0):20*(-ρ)≤7*aa+betaNodePoleAllowance k:=by
  have yo:yₙ=0:=by simp [srcEq,order0]
  have wr:5*(-ord x V)+betaWronskianConstant k≤ ord x (planeMap a)+ord x (planeMap b) - 1:=by
   rw [ord_algebraMap,ord_algebraMap]
   change 5*m+betaWronskianConstant k≤ aa+(b.rootMultiplicity x:ℤ) - 1
   clear * - Hform rContact yo orderSum order0;omega
  have both:=beta_original_off_numerator_pole x (planeMap a) (planeMap b) (planeMap h) V
   (planeMap M) (planeMap B.d) (planeMap B.e) B.R (betaContactConstant k) (betaWronskianConstant k)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
  rw [ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+betaContactConstant k - 3≤ aa ∨
   20*(-ρ)≤7*aa - 3*((b.rootMultiplicity x:ℤ) - 1)+10 - 2*betaWronskianConstant k at both
  rw [← Hform] at both
  unfold betaContactConstant betaWronskianConstant at both
  unfold betaNodePoleAllowance
  split_ifs at both ⊢ with high one
  ·have:=Hhigh high;clear * - this aaNon pole both;omega
  ·clear * - hlo aaNon pole both;omega
  ·clear * - hlo aaNon pole both;omega
 exact ⟨liftY,flat,jets,Ve,
  ⟨aaNon,hlo,Hhigh,τNon,srcEq,θNon,orderSum,gammaEq,
   bounds.1,bounds.2.1,bounds.2.2,signed,rContact,ap,bp,bh,unique,offRoot⟩,
  Hthree,k3Pole⟩
/-! ### Section 2: Local integer inequalities for `L_min`, `4 ∣ H`, and `H ≤ 2` -/
theorem local_node_lower {k:ℕ} {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk:k≤3)
  (hk3_pos:k=3→a=1∧0<ρ)
  (hk3_H:k=3→2≤ H)
  (hk3_pole:k=3→a=1→0≤ m→m≤2*γ - 5):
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
    norm_num [betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num [betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·by_cases hρ:ρ<0
   ·have hp:=B.off_numerator_pole rfl hρ
    norm_num [betaNodePoleAllowance] at hp
    by_cases ha5:5≤ a
    ·omega
    ·interval_cases a<;>omega
   ·omega
  ·obtain ⟨ha1,hρp⟩:=hk3_pos rfl
   omega
 ·have hτp:0<τ:=by omega
  have hy1:yₙ=1:=by rw [hy,ite_eq_left hτp]
  have halt:=B.third_term_alternative
  rw [hy1] at halt hθ
  interval_cases k
  ·norm_num [betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num [betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·norm_num [betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num [betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·have hH0:0≤ H:=B.middle_high (by omega)
   norm_num [betaContactConstant,betaWronskianConstant] at halt hw
   rcases halt with h1 | h2 | h3
   ·by_cases hm:0≤ m
    ·have hp:=B.plane_pole hm
     norm_num [betaContactConstant] at hp
     omega
    ·omega
   ·omega
   ·omega
  ·obtain ⟨ha1,hρp⟩:=hk3_pos rfl
   have hH2:2≤ H:=hk3_H rfl
   norm_num [betaContactConstant,betaWronskianConstant] at halt hw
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
  rw [hy0] at hθ halt
  have hD0:0≤8*a+20*ρ - 8*τ:=by
   rcases halt with h1 | h2 | h3<;>omega
  refine ⟨hD0,fun h=> by omega, ?_⟩
  intro _ heq hodd
  have hcase1:2*τ - ρ≤ m:=by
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
/-! ### Section 3: Exact scalar elimination (`U = 8α + 20r + Y - 8e ≤ 8t - 24`) -/
/-- Excess weight `t = W_F - 5242874` (definitionally equal to `betaWeight D`). -/
abbrev betaWeight (D:KerD45Data):ℤ:=(D.W_F:ℤ) - 5242874
private theorem signed_degree_links {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  let kd:=mkKerD45KData S p0 m21
  1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ) - 2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree ∧
  ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree - 2097152:=by
 have w:=native_beta_table4B_signed_degree_links data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
 dsimp only at w ⊢
 rw [natDegree_comp_X_sq,show 2*S.p.natDegree/2=S.p.natDegree by omega,← S.D1_natDegree] at w
 have qI:(q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree:=data.degree_wronskian
 have qQ:=congrArg (fun x:ℤ=> (x:ℚ)) qI
 have qL:(q.natDegree:ℚ)+2*S.D1.natDegree =
   5*(S.p.natDegree:ℚ)+(mkKerD45KData S p0 m21).K1.natDegree +
    (mkKerD45KData S p0 m21).Lam1.natDegree:=by exact_mod_cast w.1
 have rL:=congrArg (fun x:ℤ=> (x:ℚ)) w.2
 have rQ:=congrArg (fun x:ℤ=> (x:ℚ)) data.degree_rootK
 push_cast at qQ rL rQ
 exact ⟨by linarith only [qQ,qL],by linarith only [rQ,rL]⟩
theorem beta_scalar_U_bound {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  8*((D.gj 2).natDegree:ℤ)+20*spatialDegree data.R +
   (data.source.natDegree:ℤ) - 8*(data.e.natDegree:ℤ)≤8*betaWeight D - 24 ∧
  ((D.gj 2).natDegree:ℤ)≤ betaWeight D:=by
 let kd:=mkKerD45KData S p0 m21
 obtain ⟨hlink1,hlink2⟩:=signed_degree_links data G p0 m21
 have hcsInt:=data.degree_coefficient_source G.middle
 have hcsQ:((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree - 2097152 =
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
  norm_num [wY]
  omega
 have h20:20*wY≤8*D.W_F:=by
  norm_num [wY] at h5 ⊢
  omega
 have hResY_hiZ:(D.ResY.natDegree:ℤ)≤8*(D.W_F:ℤ) - 20*(wY:ℤ)+4+((D.gj 2).natDegree:ℤ):=by
  have h:=(Nat.cast_le (α:=ℤ)).mpr D.natDegree_ResY_le_col1
  simp only [Nat.cast_add,Nat.cast_sub h20,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h
 have hResY_hiQ:(D.ResY.natDegree:ℚ)≤8*(D.W_F:ℚ) - 20971500+4+((D.gj 2).natDegree:ℚ):=by
  have:=(Int.cast_le (R:=ℚ)).mpr hResY_hiZ
  push_cast [show wY=1048575 by rfl] at this
  exact this
 have hUQ:8*((D.gj 2).natDegree:ℚ)+20*(spatialDegree data.R:ℚ) +
   (data.source.natDegree:ℚ) - 8*(data.e.natDegree:ℚ) ≤
   8*((D.W_F:ℚ) - 5242874) - 24:=by
  change 1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree =
   5*(S.p.natDegree:ℚ) - 2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree at hlink1
  change ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ) =
   S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree - 2097152 at hlink2
  linarith only [hlink1,hlink2,hcsQ,hg1Q,hResY_eqQ,hResY_hiQ]
 have hU:8*((D.gj 2).natDegree:ℤ)+20*spatialDegree data.R +
   (data.source.natDegree:ℤ) - 8*(data.e.natDegree:ℤ)≤8*betaWeight D - 24:=by
  unfold betaWeight
  exact_mod_cast hUQ
 have hα:((D.gj 2).natDegree:ℤ)≤ betaWeight D:=by
  have h:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1 - 5*1048575 at h
  unfold betaWeight
  have hlo:5242875≤ D.W_F+1:=D.hWF_lo
  omega
 exact ⟨hU,hα⟩
/-! ### Section 4: Global finite-set summation & main Beta inequalities -/
private noncomputable def betaPlaceSet {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r):Finset L:=
 (Finset.univ:Finset I).map nativeDomainEmbedding ∪
 betaRoots data ∪
 ((D.gj 2).map jK).roots.toFinset ∪
 ((data.source.map jK).roots.toFinset ∪ (q.map jK).roots.toFinset) ∪
 (ratModel (extend jK data.R)).num.roots.toFinset ∪
 (ratModel (extend jK data.R)).denom.roots.toFinset
private theorem betaPlaceSet_sums {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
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
  simp only [s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
 have hbeta_sub:betaRoots data ⊆ s:=by
  intro x hx
  simp only [s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hnum_sub:(ratModel (extend jK data.R)).num.roots.toFinset ⊆ s:=by
  intro x hx
  simp only [s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inr hx)
 have hden_sub:(ratModel (extend jK data.R)).denom.roots.toFinset ⊆ s:=by
  intro x hx
  simp only [s,betaPlaceSet,Finset.mem_union]
  exact Or.inr hx
 have hsum_a:(∑ x∈s,leadingOrder D x)=((D.gj 2).natDegree:ℤ):=by
  have h:=sum_multiplicities_eq_degree ((D.gj 2).map jK) s hlead_sub
  rw [natDegree_map_eq_of_injective (jK).injective] at h
  simp only [leadingOrder,← Nat.cast_sum]
  exact_mod_cast h
 have hsum_r:(∑ x∈s,ROrder data x)=spatialDegree data.R:=by
  have h:=sum_ord_eq_intDegree (extend jK data.R) s hnum_sub hden_sub
  change (∑ x∈s,ROrder data x)=spatialDegree (extend jK data.R) at h
  rw [spatialDegree_extend jK _ data.R_ne] at h
  exact h
 have hsum_τ:(∑ x∈s,tauOrder data x)=262144+(data.e.natDegree:ℤ):=by
  have hsub: ∑ x∈betaRoots data,tauOrder data x = ∑ x∈s,tauOrder data x:=by
   apply Finset.sum_subset hbeta_sub
   intro x _ hnb
   have h0: ¬ 0<tauOrder data x:=fun hp=> hnb ((mem_betaRoots data x).mpr hp)
   have hnn:0≤ tauOrder data x:=by unfold tauOrder;exact Int.natCast_nonneg _
   omega
  rw [← hsub,tau_exact_degree data]
  exact_mod_cast data.degree_d
 have hsum_y:(∑ x∈s,sourceOrder data x)≤(data.source.natDegree:ℤ):=by
  have h:=sum_multiplicities_le_degree (data.source.map jK) s
  rw [natDegree_map_eq_of_injective (jK).injective] at h
  simp only [sourceOrder,← Nat.cast_sum]
  exact_mod_cast h
 have hsum_o:(∑ x∈s,leadingOrder D x % 2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero s hlead_sub
  have hcast: ∀ x:L,leadingOrder D x % 2=(((((D.gj 2).map jK).rootMultiplicity x % 2:ℕ):ℤ)):=by
   intro x
   unfold leadingOrder
   exact (Int.natCast_emod _ 2).symm
  simp_rw [hcast]
  rw [← Nat.cast_sum,← h]
 exact ⟨hsum_a,hsum_r,hsum_τ,hsum_y,hsum_o⟩
private theorem node_source_mapped {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):
  sourceOrder data (nativeDomainEmbedding i)=(data.source.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold sourceOrder
 rw [show nativeDomainEmbedding i=jK (BinaryIRSProfile.domain i) from rfl,
  ← eq_rootMultiplicity_map (jK).injective]
private theorem derivative_excess_int {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data):
  8*(∑ x∈betaPlaceSet data,max 0 (tauOrder data x - (F.order:ℤ))) ≤
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have hbeta_sub:betaRoots data ⊆ betaPlaceSet data:=by
  intro x hx
  simp only [betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
 have hsum_eq:(∑ x∈betaPlaceSet data,max 0 (tauOrder data x - (F.order:ℤ))) =
   ∑ x∈betaRoots data,(tauOrder data x - (F.order:ℤ)):=by
  rw [← Finset.sum_subset hbeta_sub]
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
 rw [hsum_eq]
 have hbud:=F.derivative_excess_budget
 have hHpos:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.order_pos
 have hHne:(F.order:ℚ)≠0:=ne_of_gt hHpos
 have h8H:(0:ℚ)<8*(F.order:ℚ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hbud h8H.le
 have hlhs:8*(F.order:ℚ)*(∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ) - 1)) =
   8*(∑ x∈betaRoots data,((tauOrder data x:ℚ) - (F.order:ℚ))):=by
  rw [mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  field_simp [hHne]
 have hrhs:8*(F.order:ℚ) *
   ((data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ))) =
   8*(data.e.natDegree:ℚ)+(data.source.natDegree:ℚ):=by
  field_simp [hHne]
 rw [hlhs,hrhs] at hmul
 have hcast:(8*(∑ x∈betaRoots data,(tauOrder data x - (F.order:ℤ))):ℚ) ≤
   (8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):ℚ):=by
  push_cast
  exact hmul
 exact_mod_cast hcast
private theorem middle_sum40 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (cap: ∀ i,D.k i≤3):
  (∑ x∈betaPlaceSet data,middleOrder D x)≤ betaWeight D - 2:=by
 let s:=betaPlaceSet data
 have eq (x:L):2*(((q.map jK).rootMultiplicity x):ℤ) =
   leadingOrder D x+middleOrder D x - sourceOrder data x+8*tauOrder data x:=by
  rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=> (cap i).trans (by decide)) x with
   ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
  ·exact row.wronskian_order
  ·exact row.wronskian_order
 have sum:=Finset.sum_congr (rfl:s=s) (fun x _=> eq x)
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ← Finset.mul_sum,← Finset.mul_sum] at sum
 have deg:=sum_multiplicities_le_degree (q.map jK) s
 rw [natDegree_map_eq_of_injective (jK).injective] at deg
 have bound:(∑ x∈s,(((q.map jK).rootMultiplicity x):ℤ))≤ q.natDegree:=by exact_mod_cast deg
 have wr:(q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree:=data.degree_wronskian
 unfold betaFirstDegree at wr
 have cs:=data.degree_coefficient_source G.middle
 obtain ⟨hsa,_,hsτ,hsy,_⟩:=betaPlaceSet_sums data
 have e:=D.natDegree_gj_le 1
 change (D.gj 1).natDegree≤ D.W_F+1 - 3145725 at e
 have w0:5242874≤ D.W_F:=by have h:=D.hWF_lo;change 5242875≤ D.W_F+1 at h;omega
 unfold s at sum bound
 unfold betaWeight
 have hi:((D.gj 1).natDegree:ℤ)+2≤(D.W_F:ℤ) - 5242874+2097152:=by omega
 linarith only [sum,bound,wr,cs,hsa,hsτ,hsy,hi]
private theorem bonus41_lower {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (x:L)
  (dl:rationalDerivative data.logBase41≠0):
  -((leadingOrder D x+sourceOrder data x+ROrder data x)%2) ≤
   ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)):=by
 have b:=(_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
 have h:=terminal_log_lower x b (by
  rw [rationalDerivative_extend];exact (_root_.map_ne_zero (extend jK)).mpr dl)
 rw [data.logBase41_ord,rationalDerivative_extend,←map_div₀] at h
 exact h
private theorem sum_joint42 (D:KerD45Data) (cap: ∀ i,D.k i≤3):
  (∑ i:I,jointIndicator42 (D.k i))=7417000*(D.n0:ℤ)+3694412*(D.n1:ℤ) - 3738644*(D.n3:ℤ):=by
 have hterm (i:I):jointIndicator42 (D.k i) =
   (if D.k i=0 then (7417000:ℤ) else 0) +
   (if D.k i=1 then (3694412:ℤ) else 0) +
   (if 3≤ D.k i then (-3738644:ℤ) else 0):=by
  have:=cap i
  unfold jointIndicator42
  interval_cases h:D.k i<;>decide
 have hc0:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold KerD45Data.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold KerD45Data.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=> 3≤ D.k i).card=D.n3:=by
  unfold KerD45Data.n3;congr 1
 simp_rw [hterm]
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
  ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only [nsmul_eq_mul]
 ring
private theorem sum_joint52 (D:KerD45Data) (cap: ∀ i,D.k i≤3):
  (∑ i:I,jointIndicator52 (D.k i))=7015588*(D.n0:ℤ)+3458816*(D.n1:ℤ) - 3752520*(D.n3:ℤ):=by
 have hterm (i:I):jointIndicator52 (D.k i) =
   (if D.k i=0 then (7015588:ℤ) else 0) +
   (if D.k i=1 then (3458816:ℤ) else 0) +
   (if 3≤ D.k i then (-3752520:ℤ) else 0):=by
  have:=cap i
  unfold jointIndicator52
  interval_cases h:D.k i<;>decide
 have hc0:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold KerD45Data.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold KerD45Data.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=> 3≤ D.k i).card=D.n3:=by
  unfold KerD45Data.n3;congr 1
 simp_rw [hterm]
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
  ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only [nsmul_eq_mul]
 ring
private noncomputable def betaLocal42 (alt:Bool) {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (F:NativeRootLevel data) (x:L):ℤ:=
 if F.j≤2 then
  small42 alt F.order (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
 else if F.j=3 then
  if rationalDerivative data.logBase41=0 then
   flatCharge8 alt (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x) (data.phi54 x)
  else
   active8 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
    (ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)))
 else
  if rationalDerivative data.logBase41=0 then
   constant16 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x) (data.phi54 x)
  else if F.j=4 then
   active16 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
    (ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)))
  else
   active32 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
    (ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)))
private theorem small_order42 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h:F.j≤2):
  (F.order:ℤ)=1∨(F.order:ℤ)=2∨(F.order:ℤ)=4:=by
 unfold NativeRootLevel.order
 interval_cases F.j<;>decide
private theorem high_order42 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2):
  (8:ℤ)∣(F.order:ℤ):=by
 have hh:8∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 3≤ F.j by omega)
 exact_mod_cast hh
private theorem tall_order43 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2) (n:F.j≠3):
  (16:ℤ)∣(F.order:ℤ):=by
 have hh:16∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 4≤ F.j by omega)
 exact_mod_cast hh
private theorem tall_order44 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (h: ¬ F.j≤2) (n:F.j≠3) (m:F.j≠4):
  (32:ℤ)∣(F.order:ℤ):=by
 have hh:32∣F.order:=by
  unfold NativeRootLevel.order
  exact pow_dvd_pow 2 (show 5≤ F.j by omega)
 exact_mod_cast hh
private theorem locator_simple44 (i:I):
  Ndom≠0∧Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw [line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw [z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) dn
 rw [line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (locator_root i)
 exact ⟨nn,by omega⟩
private theorem middle_mult44 {D:KerD45Data} (i:I) (bn:D.gj 1≠0)
  (hi:1≤ ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)):
  2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
 obtain ⟨mn,ms⟩:=locator_simple44 i
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
 rw [ord_div _ (nz _ bn) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one] at hi
 omega
private theorem sumLog54 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (qn:q≠0):
  (∑ x∈betaPlaceSet data,data.phi54 x)≤0:=by
 apply data.sum54 qn
 intro x hx
 have miss (f:L[X]) (cover:f.roots.toFinset⊆betaPlaceSet data):
   f.rootMultiplicity x=0:=by
  rw [←count_roots]
  exact Multiset.count_eq_zero.mpr (fun h=> hx (cover (Multiset.mem_toFinset.mpr h)))
 rw [data.Zord54 qn,miss,miss]
 ·simp
 all_goals intro y hy;clear * - hy;simp only [betaPlaceSet,Finset.mem_union];tauto

private theorem hard54 {a H ρ τ y θ γ m:ℤ} (B:BetaNodeOrders 1 a H ρ τ y θ γ m)
  (D:betaD a ρ τ= -8) (ht:8≤τ) (ha:5≤a) (he:H=a+1)
  (hr:1≤a+3+4*ρ) (gap:a+5≤2*τ-ρ-1):
  y=1∧θ=a+4*τ∧m≤4*τ∧a+5≤m:=by
 have high:=(k1_limit42 B D).2
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have h:=B.wronskian_order
 have alt:betaContactConstant 1≤a+3+y+4*ρ-8*τ ∨
   a-4*m≤a+3+y+4*ρ-8*τ∨1+H-2*m≤a+3+y+4*ρ-8*τ:=by
  by_contra! n
  have:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,n.2.1,n.2.2⟩))).1
  omega
 norm_num [betaContactConstant] at alt
 unfold betaD at D
 clear B
 rcases alt with h|h|h<;>omega

private theorem second_node54 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
 (B:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r) (i:I) (liftY:Fld[X])
 (price credit:ℤ) :
 let x:=BinaryIRSProfile.domain i
 let a:ℤ:=(D.gj 2).rootMultiplicity x
 let H:=ord x (planeMap (D.gj 1)/planeMap Ndom)
 let ρ:=ord x B.R
 let τ:ℤ:=B.d.rootMultiplicity x
 let y:ℤ:=B.source.rootMultiplicity x
 let θ:ℤ:=q.rootMultiplicity x
 let φ:=B.phi54 (nativeDomainEmbedding i)
 BetaNodeOrders (D.k i) a H ρ τ y θ (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) →
 (D.k i=1→2≤(D.gj 2).rootMultiplicity x→2≤(D.gj 1).rootMultiplicity x→
   32≤ q.rootMultiplicity x→(D.f0.map (evalRingHom x)).coeff 4=0→price≤credit) →
 -((θ+y)%2)≤φ ∧
 (D.k i=1→betaD a ρ τ= -8→8≤τ→5≤a→H=a+1→1≤a+3+4*ρ→a+5≤2*τ-ρ-1→5≤φ∨price≤credit):=by
 intro x a H ρ τ y θ φ row pay
 constructor
 ·have lo:=B.low54 G.qNonzero (jK x)
  rw [←eq_rootMultiplicity_map (jK).injective,←eq_rootMultiplicity_map (jK).injective,add_comm] at lo
  exact lo
 intro hk hd ht ha he hr gap
 rw [hk] at row
 obtain ⟨hy,hq,hm,hg⟩:=hard54 row hd ht ha he hr gap
 rcases B.second54 x liftY G.qNonzero (locator_simple44 i).2 a τ _ rfl rfl rfl hy hq ha
    (by omega) ht hm hg with coeff|lg
 ·right
  exact pay hk (by change 2≤(D.gj 2).rootMultiplicity x;dsimp only [a] at ha;omega)
   (middle_mult44 i G.middle (by change 1≤H;omega))
   (by dsimp only [θ] at hq;omega) coeff
 exact Or.inl lg
theorem beta_direct_low52 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r) (F:NativeRootLevel data)
  (low52:F.j≤3) (p0:S.P0=0) (m21:S.M21≠0)
  (cap: ∀ i,D.k i≤3)
  (J:Finset I) (hit: ∀ i,((D.k i=1∧2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) ∨
   (D.k i=2∧1≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→i∈J)
  (J₄:Finset I)
  (hit₄:∀ i,D.k i=1→2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)→
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)→32≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0→i∈J₄)
  (prim: ∀ i,D.k i=3→D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3999300*262144+10000000+747464*((denominator (D.gj 2)).natDegree:ℤ) ≤
   4000000*betaWeight D+7417000*(D.n0:ℤ)+3694412*(D.n1:ℤ)-3738644*(D.n3:ℤ)+(if F.j≤2 then 82516 else 165032:ℤ)*J.card+512000*J₄.card-
    25948*((nativeExceptionalTwoSites D).card:ℤ):=by
 obtain ⟨alt,hcase⟩: ∃ alt:Bool,if alt then
   ((D.gj 2).natDegree:ℤ)+4*spatialDegree data.R≤(D.W_F:ℤ)-5242874-4
  else 3*((D.gj 2).natDegree:ℤ)+8*spatialDegree data.R+data.source.natDegree-
   8*(data.e.natDegree:ℤ)≤3*((D.W_F:ℤ)-5242874)-8:=by
  rcases beta_infinity48 data G with first|second
  ·exact ⟨true,first⟩
  ·exact ⟨false,second⟩
 let s:=betaPlaceSet data
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only [s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 let credit (i:I):ℤ:=(if i∈J then (if F.j≤2 then 82516 else 165032) else 0)+(if i∈J₄ then 512000 else 0)
 have total:(∑ i:I,credit i)=(if F.j≤2 then 82516 else 165032:ℤ)*J.card+512000*J₄.card:=by
  simp only [credit,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
   Finset.sum_const,nsmul_eq_mul]
  ring
 have penalty:
   (∑ i:I,penalty47 (D.k i) (leadingOrder D (nativeDomainEmbedding i))) =
    25948*((nativeExceptionalTwoSites D).card:ℤ):=by
  have pt (i:I):
    penalty47 (D.k i) (leadingOrder D (nativeDomainEmbedding i)) =
     if D.k i=2∧(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then 25948 else 0:=by
   rw [node_leading_mapped]
   have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.g2_ne_zero
   unfold penalty47 nodeLeading
   simp only [Polynomial.IsRoot] at mult
   by_cases k:D.k i=2
   ·have cond:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
      (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
     refine Iff.trans ?_ mult
     clear * - mult;omega
    simp only [k,true_and,cond]
   simp [k]
  simp only [pt,←Finset.sum_filter,nativeExceptionalTwoSites,Finset.sum_const,nsmul_eq_mul]
  ring
 have hnode_pt (i:I):
   747464*(leadingOrder D (nativeDomainEmbedding i)%2)+
    penalty47 (D.k i) (leadingOrder D (nativeDomainEmbedding i)) ≤
   betaLocal42 alt data F (nativeDomainEmbedding i)+jointIndicator42 (D.k i)+credit i:=by
  have nc:0≤ credit i:=by unfold credit;split_ifs<;>decide
  obtain ⟨liftY,_,_,_,row,hH3,hpole3⟩:=
   native_beta_node_orders_k3 data i ((cap i).trans (by decide))
    G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have hk3_pos (hk:D.k i=3):
    ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ)=1 ∧
    0<ord (BinaryIRSProfile.domain i) data.R:=
   native_positive_at_three data G i hk (prim i hk)
  obtain ⟨hL,h0,h3,ho⟩:=local_node_lower row (cap i) hk3_pos hH3 hpole3
  have gain (high:¬F.j≤2):((D.k i=1∧2≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ)) ∨
    (D.k i=2∧1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))) →
   1≤ ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom) →
   8≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)→165032≤ credit i:=by
   intro hk h ht
   have deep:=hit i (by clear * - hk;omega) (middle_mult44 i G.middle h) (by
    have sy:=row.source_order
    have wr:=row.wronskian_order
    rw [if_neg high]
    clear * - hk h ht sy wr;split_ifs at sy<;>omega)
   simp [credit,deep,high]<;>split_ifs<;>omega
  have gain4 (small:F.j≤2) (hk:D.k i=1)
    (ha:2≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
    (hh:1≤ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
    (ht:4≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):82516≤credit i:=by
   have deep:=hit i (Or.inl ⟨hk,by clear * - ha;omega⟩) (middle_mult44 i G.middle hh) (by
    have sy:=row.source_order
    have wr:=row.wronskian_order
    rw [if_pos small]
    clear * - ha hh ht sy wr;split_ifs at sy<;>omega)
   simp [credit,deep,small]<;>split_ifs<;>omega
  have one:=data.k1_lower42 i liftY G.middle row
  rw [node_leading_mapped]
  unfold betaLocal42
  rw [node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_source_mapped,node_middle_mapped D G.middle]
  have div:=F.order_divides (nativeDomainEmbedding i)
  rw [node_tau_mapped] at div
  by_cases sm:F.j≤2
  ·rw [ite_eq_left sm]
   exact small_node42 alt row (cap i) (small_order42 F sm) div hL h0 h3 ho (fun hk=> (hk3_pos hk).1) one (credit i) nc (gain4 sm)
  obtain ⟨pl54,tight⟩:=second_node54 data G i liftY 677032 (credit i) row (by
   intro one lead mid many z
   have deep:=hit i (Or.inl ⟨one,lead⟩) mid (by rw [ite_eq_right sm];exact many)
   have core:=hit₄ i one lead mid many z
   simp [credit,core,deep,sm])
  rw [ite_eq_right sm]
  by_cases lev:F.j=3
  ·rw [ite_eq_left lev]
   apply node8 alt row (cap i) ((high_order42 F sm).trans div) hL h0 h3 ho (fun hk=> (hk3_pos hk).1) one (credit i) nc (gain sm)
   by_cases dl:rationalDerivative data.logBase41=0
   ·left
    refine ⟨_,by rw [ite_eq_left dl];rfl,pl54,tight,?_,?_⟩
    ·have even:ord (nativeDomainEmbedding i) (extend jK data.logBase41)%2=0:=by
      by_contra h
      have nz:=(_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
      have bad:=(rational_derivative_odd_order (nativeDomainEmbedding i) nz (by clear * - h;omega)).1
      exact bad (by rw [rationalDerivative_extend,dl,map_zero])
     rw [data.logBase41_ord] at even
     change ((leadingOrder D (nativeDomainEmbedding i)+sourceOrder data (nativeDomainEmbedding i)+ROrder data (nativeDomainEmbedding i))%2=0) at even
     rw [node_leading_mapped,node_source_mapped,node_rOrder_mapped] at even
     exact even
    intro two hr hard
    exact data.k2_deep47 i liftY G.middle row two hr hard dl
   right
   have low:=bonus41_lower data (nativeDomainEmbedding i) dl
   rw [node_leading_mapped,node_rOrder_mapped,node_source_mapped] at low
   refine ⟨_,?_,low,data.logBase41_local _ liftY dl⟩
   rw [ite_eq_right dl];rfl
  clear * - low52 sm lev;omega
 have hext_pt (x:L) (hx:x∈ext):
   747464*(leadingOrder D x%2)≤ betaLocal42 alt data F x:=by
  have hout:Outside x:=by
   intro i hi
   exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨liftY,_,row,hpole⟩:=
   native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x hout
  have hpole':tauOrder data x=0→ROrder data x<0 →
    BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x):=by
   intro ht hr
   have ht0:(data.d.map jK).rootMultiplicity x=0:=by
    unfold tauOrder at ht;exact_mod_cast ht
   exact hpole ht0 hr
  obtain ⟨hD,ho,he⟩:=local_exterior_lower row hpole'
  have pl54:=data.low54 G.qNonzero x
  rw [add_comm] at pl54
  unfold betaLocal42
  rw [exterior_middle_eq D G.middle x hout]
  by_cases sm:F.j≤2
  ·rw [ite_eq_left sm]
   exact small_ext42 alt row (small_order42 F sm) (F.order_divides x) hD ho (fun i j k=> (he i j k).1)
  rw [ite_eq_right sm]
  by_cases lev:F.j=3
  ·rw [ite_eq_left lev]
   apply ext8 alt row ((high_order42 F sm).trans (F.order_divides x)) hD ho (fun i j k=> (he i j k).1)
   by_cases dl:rationalDerivative data.logBase41=0
   ·left
    refine ⟨_,by rw [ite_eq_left dl];rfl,pl54,?_⟩
    have even:ord x (extend jK data.logBase41)%2=0:=by
     by_contra h
     have nz:=(_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
     have n:=(rational_derivative_odd_order x nz (by clear * - h;omega)).1
     exact n (by rw [rationalDerivative_extend,dl,map_zero])
    rw [data.logBase41_ord] at even
    exact even
   right
   exact ⟨_,by rw [ite_eq_right dl];rfl,bonus41_lower data x dl⟩
  clear * - low52 sm lev;omega
 have hsum_nodes:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode_pt i)
 have hsum_ext:=Finset.sum_le_sum (s:=ext) hext_pt
 have hsum_all:
   (∑ x∈s,747464*(leadingOrder D x%2)) ≤
    (∑ x∈s,betaLocal42 alt data F x)+(∑ i:I,jointIndicator42 (D.k i))+(if F.j≤2 then 82516 else 165032:ℤ)*J.card+512000*J₄.card -
     25948*((nativeExceptionalTwoSites D).card:ℤ):=by
  rw [← hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,
   Finset.sum_map,Finset.sum_map]
  simp only [Finset.sum_add_distrib,total,penalty] at hsum_nodes
  linarith only [hsum_nodes,hsum_ext]
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 have hind:=sum_joint42 D cap
 have cost54:=sumLog54 data G.qNonzero
 have hU:=(beta_scalar_U_bound data G p0 m21).1
 have hm:=middle_sum40 data G cap
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 unfold s at hsum_all
 rw [← Finset.mul_sum,hso,hind] at hsum_all
 by_cases sm:F.j≤2
 ·rw [ite_eq_left sm]
  have hc:=derivative_excess_int F
  by_cases four:(F.order:ℤ)=4
  ·by_cases cond52:alt=true
   ·rw [ite_eq_left cond52] at hcase
    simp only [betaLocal42,ite_eq_left sm,small42,ite_eq_left four,ite_eq_left cond52,smallFour47,betaD,mul_add,mul_sub,
     Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
    rw [hsa,hsr,hsτ] at hsum_all
    unfold betaWeight at hm hU ⊢
    linarith only [hm,hU,hsy,he,hc,hsum_all,hcase]
   rw [ite_eq_right cond52] at hcase
   simp only [betaLocal42,ite_eq_left sm,small42,ite_eq_left four,ite_eq_right cond52,smallFourB52,betaD,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
   rw [hsa,hsr,hsτ] at hsum_all
   unfold betaWeight at hm hU ⊢
   linarith only [hm,hU,hsy,he,hc,hsum_all,hcase]
  simp only [betaLocal42,ite_eq_left sm,small42,ite_eq_right four,smallTwo47,betaD,mul_add,mul_sub,
   Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
  rw [hsa,hsr,hsτ] at hsum_all
  linarith only [hm,hU,hsy,he,hc,hsum_all]
 rw [ite_eq_right sm]
 by_cases dl:rationalDerivative data.logBase41=0
 ·by_cases lev:F.j=3
  ·
   have hc:=derivative_excess_int F
   have level:F.order=8:=by unfold NativeRootLevel.order;rw [lev];rfl
   rw [level] at hc
   change 8*(∑ x∈betaPlaceSet data,max 0 (tauOrder data x - 8)) ≤
     8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ) at hc
   by_cases cond52:alt=true
   ·rw [ite_eq_left cond52] at hcase
    simp only [betaLocal42,ite_eq_right sm,ite_eq_left lev,ite_eq_left dl,flatCharge8,ite_eq_left cond52,constant8,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
     Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
    rw [hsa,hsr,hsτ] at hsum_all
    unfold betaWeight at hm hU ⊢
    linarith only [cost54,hm,hU,hsy,he,hc,hsum_all,hcase]
   rw [ite_eq_right cond52] at hcase
   simp only [betaLocal42,ite_eq_right sm,ite_eq_left lev,ite_eq_left dl,flatCharge8,ite_eq_right cond52,constantB8,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
   rw [hsa,hsr,hsτ] at hsum_all
   unfold betaWeight at hm hU ⊢
   linarith only [cost54,hm,hU,hsy,he,hc,hsum_all,hcase]
  clear * - low52 sm lev;omega
 have support (x:L) (hx:x∉betaPlaceSet data):ord x (extend jK data.logBase41)=0:=by
  have miss (f:L[X]) (cover:f.roots.toFinset⊆betaPlaceSet data):
    f.rootMultiplicity x=0:=by
   rw [←count_roots]
   exact Multiset.count_eq_zero.mpr (fun h=> hx (cover (Multiset.mem_toFinset.mpr h)))
  rw [data.logBase41_ord]
  unfold ord
  rw [miss,miss,miss,miss]
  ·simp
  all_goals intro y hy;clear * - hy;simp only [betaPlaceSet,Finset.mem_union];tauto
 have log:=log_base_sum41 data.logBase41 data.logBase41_ne dl (betaPlaceSet data) support
 by_cases lev:F.j=3
 ·
  have hc:=derivative_excess_int F
  have level:F.order=8:=by unfold NativeRootLevel.order;rw [lev];rfl
  rw [level] at hc
  change 8*(∑ x∈betaPlaceSet data,max 0 (tauOrder data x - 8)) ≤
    8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ) at hc
  simp only [betaLocal42,ite_eq_right sm,ite_eq_left lev,ite_eq_right dl,active8,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
   Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
  rw [hsa,hsr,hsτ] at hsum_all
  linarith only [hm,hU,hsy,he,log,hc,hsum_all]
 clear * - low52 sm lev;omega
theorem beta_direct_tall52 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r) (F:NativeRootLevel data)
  (tall52:4≤F.j) (p0:S.P0=0) (m21:S.M21≠0)
  (cap: ∀ i,D.k i≤3)
  (J:Finset I) (hit: ∀ i,((D.k i=1∧2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) ∨
   (D.k i=2∧1≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
    32≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→i∈J)
  (J₄:Finset I)
  (hit₄:∀ i,D.k i=1→2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)→
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)→32≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0→i∈J₄)
  (prim: ∀ i,D.k i=3→D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3963200*262144+10000000+844252*((denominator (D.gj 2)).natDegree:ℤ) ≤
   4000000*betaWeight D+7015588*(D.n0:ℤ)+3458816*(D.n1:ℤ)-3752520*(D.n3:ℤ)+150596*J.card+512000*J₄.card-
    95272*((nativeExceptionalTwoSites D).card:ℤ):=by
 let s:=betaPlaceSet data
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only [s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 let credit (i:I):ℤ:=(if i∈J then 150596 else 0)+(if i∈J₄ then 512000 else 0)
 have total:(∑ i:I,credit i)=150596*J.card+512000*J₄.card:=by
  simp only [credit,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
   Finset.sum_const,nsmul_eq_mul]
  ring
 have penalty:
   (∑ i:I,penalty52 (D.k i) (leadingOrder D (nativeDomainEmbedding i))) =
    95272*((nativeExceptionalTwoSites D).card:ℤ):=by
  have pt (i:I):
    penalty52 (D.k i) (leadingOrder D (nativeDomainEmbedding i)) =
     if D.k i=2∧(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then 95272 else 0:=by
   rw [node_leading_mapped]
   have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.g2_ne_zero
   unfold penalty52 nodeLeading
   simp only [Polynomial.IsRoot] at mult
   by_cases k:D.k i=2
   ·have cond:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
      (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
     refine Iff.trans ?_ mult
     clear * - mult;omega
    simp only [k,true_and,cond]
   simp [k]
  simp only [pt,←Finset.sum_filter,nativeExceptionalTwoSites,Finset.sum_const,nsmul_eq_mul]
  ring
 have hnode_pt (i:I):
   844252*(leadingOrder D (nativeDomainEmbedding i)%2)+
    penalty52 (D.k i) (leadingOrder D (nativeDomainEmbedding i)) ≤
   betaLocal42 true data F (nativeDomainEmbedding i)+jointIndicator52 (D.k i)+credit i:=by
  have nc:0≤ credit i:=by unfold credit;split_ifs<;>decide
  obtain ⟨liftY,_,_,_,row,hH3,hpole3⟩:=
   native_beta_node_orders_k3 data i ((cap i).trans (by decide))
    G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have hk3_pos (hk:D.k i=3):
    ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ)=1 ∧
    0<ord (BinaryIRSProfile.domain i) data.R:=
   native_positive_at_three data G i hk (prim i hk)
  obtain ⟨hL,h0,h3,ho⟩:=local_node_lower row (cap i) hk3_pos hH3 hpole3
  have gain:((D.k i=1∧2≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ)) ∨
    (D.k i=2∧1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))) →
   1≤ ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom) →
   8≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)→150596≤ credit i:=by
   intro hk h ht
   have deep:=hit i (by clear * - hk;omega) (middle_mult44 i G.middle h) (by
    have sy:=row.source_order
    have wr:=row.wronskian_order
    clear * - hk h ht sy wr;split_ifs at sy<;>omega)
   simp [credit,deep]<;>split_ifs<;>omega
  have one:=data.k1_lower42 i liftY G.middle row
  rw [node_leading_mapped]
  unfold betaLocal42
  rw [node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_source_mapped,node_middle_mapped D G.middle]
  have div:=F.order_divides (nativeDomainEmbedding i)
  rw [node_tau_mapped] at div
  have sm:¬F.j≤2:=by clear * - tall52;omega
  have lev:F.j≠3:=by clear * - tall52;omega
  obtain ⟨pl54,tight⟩:=second_node54 data G i liftY 662596 (credit i) row (by
   intro one lead mid many z
   have deep:=hit i (Or.inl ⟨one,lead⟩) mid (by exact many)
   have core:=hit₄ i one lead mid many z
   simp [credit,core,deep])
  rw [ite_eq_right sm]
  rw [ite_eq_right lev]
  by_cases four:F.j=4
  ·simp only [ite_eq_left four]
   apply node16 row (cap i) ((tall_order43 F sm lev).trans div) hL h0 h3 ho (fun hk=> (hk3_pos hk).1) one (credit i) nc gain
   by_cases dl:rationalDerivative data.logBase41=0
   ·left
    exact ⟨_,by rw [ite_eq_left dl];rfl,pl54,tight⟩
   right
   have low:=bonus41_lower data (nativeDomainEmbedding i) dl
   rw [node_leading_mapped,node_rOrder_mapped,node_source_mapped] at low
   refine ⟨_,?_,low,data.logBase41_local _ liftY dl⟩
   rw [ite_eq_right dl];rfl
  simp only [ite_eq_right four]
  apply node32 row (cap i) ((tall_order44 F sm lev four).trans div) hL h0 h3 ho (fun hk=> (hk3_pos hk).1) one (credit i) nc gain
  by_cases dl:rationalDerivative data.logBase41=0
  ·left
   exact ⟨_,by rw [ite_eq_left dl];rfl,pl54,tight⟩
  right
  have low:=bonus41_lower data (nativeDomainEmbedding i) dl
  rw [node_leading_mapped,node_rOrder_mapped,node_source_mapped] at low
  refine ⟨_,?_,low,data.logBase41_local _ liftY dl⟩
  rw [ite_eq_right dl];rfl
 have hext_pt (x:L) (hx:x∈ext):
   844252*(leadingOrder D x%2)≤ betaLocal42 true data F x:=by
  have hout:Outside x:=by
   intro i hi
   exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨liftY,_,row,hpole⟩:=
   native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x hout
  have hpole':tauOrder data x=0→ROrder data x<0 →
    BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x):=by
   intro ht hr
   have ht0:(data.d.map jK).rootMultiplicity x=0:=by
    unfold tauOrder at ht;exact_mod_cast ht
   exact hpole ht0 hr
  obtain ⟨hD,ho,he⟩:=local_exterior_lower row hpole'
  have pl54:=data.low54 G.qNonzero x
  rw [add_comm] at pl54
  unfold betaLocal42
  rw [exterior_middle_eq D G.middle x hout]
  have sm:¬F.j≤2:=by clear * - tall52;omega
  have lev:F.j≠3:=by clear * - tall52;omega
  rw [ite_eq_right sm]
  rw [ite_eq_right lev]
  by_cases four:F.j=4
  ·simp only [ite_eq_left four]
   apply ext16 row ((tall_order43 F sm lev).trans (F.order_divides x)) hD ho (fun i j k=> (he i j k).1)
   by_cases dl:rationalDerivative data.logBase41=0
   ·left
    refine ⟨_,by rw [ite_eq_left dl];rfl,pl54,?_⟩
    have even:ord x (extend jK data.logBase41)%2=0:=by
     by_contra h
     have nz:=(_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
     have n:=(rational_derivative_odd_order x nz (by clear * - h;omega)).1
     exact n (by rw [rationalDerivative_extend,dl,map_zero])
    rw [data.logBase41_ord] at even
    exact even
   right
   refine ⟨_,by rw [ite_eq_right dl];rfl,bonus41_lower data x dl,?_⟩
   intro ha hr ht
   change (((D.gj 2).map jK).rootMultiplicity x:ℤ)=6 at ha
   change ord x (extend jK data.R)=4 at hr
   change ((data.d.map jK).rootMultiplicity x:ℤ)=16 at ht
   exact data.logBase46_outside x liftY dl ha hr ht
    (row.source_unit_at_denominator_root (by clear * - ht;omega)) (by
     have hd:=row.determinant_order
     have hp:=row.plane_pole
     omega)
  simp only [ite_eq_right four]
  apply ext32 row ((tall_order44 F sm lev four).trans (F.order_divides x)) hD ho (fun i j k=> (he i j k).1)
  by_cases dl:rationalDerivative data.logBase41=0
  ·left
   refine ⟨_,by rw [ite_eq_left dl];rfl,pl54,?_⟩
   have even:ord x (extend jK data.logBase41)%2=0:=by
    by_contra h
    have nz:=(_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
    have n:=(rational_derivative_odd_order x nz (by clear * - h;omega)).1
    exact n (by rw [rationalDerivative_extend,dl,map_zero])
   rw [data.logBase41_ord] at even
   exact even
  right
  exact ⟨_,by rw [ite_eq_right dl];rfl,bonus41_lower data x dl⟩
 have hsum_nodes:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode_pt i)
 have hsum_ext:=Finset.sum_le_sum (s:=ext) hext_pt
 have hsum_all:
   (∑ x∈s,844252*(leadingOrder D x%2)) ≤
    (∑ x∈s,betaLocal42 true data F x)+(∑ i:I,jointIndicator52 (D.k i))+150596*J.card+512000*J₄.card -
     95272*((nativeExceptionalTwoSites D).card:ℤ):=by
  rw [← hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,
   Finset.sum_map,Finset.sum_map]
  simp only [Finset.sum_add_distrib,total,penalty] at hsum_nodes
  linarith only [hsum_nodes,hsum_ext]
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 have hind:=sum_joint52 D cap
 have cost54:=sumLog54 data G.qNonzero
 have hU:=(beta_scalar_U_bound data G p0 m21).1
 have hm:=middle_sum40 data G cap
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 unfold s at hsum_all
 rw [← Finset.mul_sum,hso,hind] at hsum_all
 have sm:¬F.j≤2:=by clear * - tall52;omega
 have lev:F.j≠3:=by clear * - tall52;omega
 by_cases dl:rationalDerivative data.logBase41=0
 ·simp only [betaLocal42,ite_eq_right sm,ite_eq_right lev,ite_eq_left dl,constant16,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
   Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
  rw [hsa,hsr,hsτ] at hsum_all
  rcases beta_infinity48 data G with hb | hb <;>
   unfold betaWeight at hm hU ⊢<;>linarith only [cost54,hm,hU,hsy,he,hsum_all,hb]
 have support (x:L) (hx:x∉betaPlaceSet data):ord x (extend jK data.logBase41)=0:=by
  have miss (f:L[X]) (cover:f.roots.toFinset⊆betaPlaceSet data):
    f.rootMultiplicity x=0:=by
   rw [←count_roots]
   exact Multiset.count_eq_zero.mpr (fun h=> hx (cover (Multiset.mem_toFinset.mpr h)))
  rw [data.logBase41_ord]
  unfold ord
  rw [miss,miss,miss,miss]
  ·simp
  all_goals intro y hy;clear * - hy;simp only [betaPlaceSet,Finset.mem_union];tauto
 have log:=log_base_sum41 data.logBase41 data.logBase41_ne dl (betaPlaceSet data) support
 by_cases four:F.j=4
 ·have hc:=derivative_excess_int F
  have level:F.order=16:=by unfold NativeRootLevel.order;rw [four];rfl
  rw [level] at hc
  change 8*(∑ x∈betaPlaceSet data,max 0 (tauOrder data x - 16)) ≤
    8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ) at hc
  simp only [betaLocal42,ite_eq_right sm,ite_eq_right lev,ite_eq_right dl,ite_eq_left four,active16,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
   Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
  rw [hsa,hsr,hsτ] at hsum_all
  linarith only [hm,hU,hsy,he,log,hc,hsum_all]
 simp only [betaLocal42,ite_eq_right sm,ite_eq_right lev,ite_eq_right dl,ite_eq_right four,active32,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
  Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
 rw [hsa,hsr,hsτ] at hsum_all
 linarith only [hm,hU,hsy,he,log,hsum_all]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end
section
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open P64LineOrder B6402HardFactor B6402MixedDegree B6407Table4Common B6407NativePlace
open B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem reduced_den_le_weight {u₀ u₁:I→Fld} {q:ℕ}
  (f:Model u₀ u₁ q) (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  (den.natDegree:ℤ)≤(f.WF:ℤ) - 5242874:=by
 have part:=factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
 have w:=part.2.1
 rw [f.fw] at w
 change den.natDegree+4*1048575+(1048575 - 1)≤ f.WF at w
 omega
/-- We only request the credit on the sites that use a high multiplicity of Q.
The degree budget then fits inside the fixed cap selected before specialization. -/
private theorem credit_limit46 {D:KerD45Data} {p Q r:Fld[X]}
  (G:PlaceInputs D p Q r) (wf:D.W_F≤5622500) (J:Finset I)
  (many: ∀ i∈J,32≤ Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card≤45000:=by
 have limits:=sum_multiplicities_le_degree Q (J.map BinaryIRSProfile.domain)
 rw [Finset.sum_map] at limits
 have points:J.card*32≤ Q.natDegree:=by
  have low:=Finset.sum_le_sum (s:=J) (fun i hi=> many i hi)
  rw [Finset.sum_const,nsmul_eq_mul] at low
  exact low.trans limits
 have qdeg:2*Q.natDegree≤(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw [← natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.natDegree_gj_le 2
 have f1:=D.natDegree_gj_le 1
 change (D.gj 2).natDegree≤ D.W_F+1 - 5242875 at f2
 change (D.gj 1).natDegree≤ D.W_F+1 - 3145725 at f1
 omega
private theorem credit_limit53 {D:KerD45Data} {p Q r:Fld[X]}
  (G:PlaceInputs D p Q r) (wf:D.W_F≤5622500) (J:Finset I)
  (many: ∀ i∈J,16≤ Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card≤90000:=by
 have limits:=sum_multiplicities_le_degree Q (J.map BinaryIRSProfile.domain)
 rw [Finset.sum_map] at limits
 have points:J.card*16≤ Q.natDegree:=by
  have low:=Finset.sum_le_sum (s:=J) (fun i hi=> many i hi)
  rw [Finset.sum_const,nsmul_eq_mul] at low
  exact low.trans limits
 have qdeg:2*Q.natDegree≤(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw [← natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.natDegree_gj_le 2
 have f1:=D.natDegree_gj_le 1
 change (D.gj 2).natDegree≤ D.W_F+1 - 5242875 at f2
 change (D.gj 1).natDegree≤ D.W_F+1 - 3145725 at f1
 omega
/-- Direct payment for each of the three height classes. -/
theorem beta_direct_close_6430 {u₀ u₁:I→Fld} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5622500) (height:mixed q f.F≤42*q) (window:HeightWindow53 f)
  (cap: ∀ i,f.k i≤3)
  (plane:f.WF - 5242874+2*(count f.k 0+count f.k 1)≤482480)
  (middle38:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)≤313000000+1051*count f.k 3)
  (ev38:exceptionalCount f+3*(three f).card≤205380)
  (deriv:3*(f.WF - 5242874)+4*(count f.k 0+count f.k 1)<1048576+2*count f.k 3)
  (h01:count f.k 0+count f.k 1≤241240)
  (hEn3:exceptionalCount f+(three f).card≤205380)
  (hn3:(three f).card≤68460)
  (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<66601)
  {z:Fld} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (p0:s.P0=0) (m21:s.M21≠0)
  {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  FamilyPayment u₀ u₁ q S P Az
   (5647000000000000000*q - 500000000*q - escapeReserve q - denominatorReserve q):=by
 have capD: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ cap i
 have sc:=same_counts d cap
 have hwt:betaWeight d.D=(f.WF:ℤ) - 5242874:=by
  unfold betaWeight;rw [d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have htau_le:(den.natDegree:ℤ)≤(f.WF:ℤ) - 5242874:=reduced_den_le_weight f den red
 have hthree_eq:(three f).card=count f.k 3:=rfl
 let J:=(eligible46 f).filter (fun i=> 32≤ Q.rootMultiplicity (BinaryIRSProfile.domain i))
 have card:J.card≤(selected46 f).card:=by
  rw [selected46_card]
  refine le_min (credit_limit46 G (by rw [d.weight];exact wfHi) J ?_) (Finset.card_le_card (Finset.filter_subset _ _))
  exact fun _ h=> (Finset.mem_filter.mp h).2
 let J₄:=(tightOnes54 f).filter (fun i=>32≤ Q.rootMultiplicity (BinaryIRSProfile.domain i))
 have card₄:J₄.card≤(tightMarked54 f).card:=by
  refine le_trans (le_min (credit_limit46 G (by rw [d.weight];exact wfHi) J₄ ?_)
   (Finset.card_le_card (Finset.filter_subset _ _))) tightMarked54_bound
  exact fun _ h=> (Finset.mem_filter.mp h).2
 obtain ⟨F⟩:=native_root_level_exists data
 by_cases low52:F.j≤3
 ·let threshold:=if F.j≤2 then 16 else 32
  let JS:=(eligible46 f).filter (fun i=> threshold≤ Q.rootMultiplicity (BinaryIRSProfile.domain i))
  have creditBound:(if F.j≤2 then 82516 else 165032:ℤ)*JS.card≤165032*((selected46 f).card:ℤ):=by
   by_cases sm:F.j≤2
   ·rw [if_pos sm,selected46_card]
    have few:JS.card≤90000:=credit_limit53 G (by rw [d.weight];exact wfHi) JS (by
     intro i hi
     simpa only [threshold,if_pos sm] using (Finset.mem_filter.mp hi).2)
    have sub:JS.card≤(eligible46 f).card:=Finset.card_le_card (Finset.filter_subset _ _)
    clear * - few sub;omega
   ·have eq:JS=J:=by simp only [JS,J,threshold,if_neg sm]
    rw [if_neg sm,eq]
    clear * - card;omega
  have raw:=beta_direct_low52 data G F low52 p0 m21 capD JS
   (fun i k b t=> by
    refine Finset.mem_filter.mpr ⟨?_,t⟩
    rcases k with ⟨k,a⟩|⟨k,a⟩
    ·exact Finset.mem_union_right _ (hit_shallowOnes45 d i k G.middle a (by clear * - b;omega))
    ·exact Finset.mem_union_left _ (hit_thinTwos46 d i k G.middle a b)) J₄
   (fun i k a b t c=> Finset.mem_filter.mpr ⟨hit54 d i k G.middle a b c,t⟩)
   (fun i _=> d.primitiveFibre i)
  have exc:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
   rw [nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
   rfl
  rw [hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw
  have common:=raw.trans (sub_le_sub (add_le_add (add_le_add_right creditBound _) (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr card₄) (by decide:(0:ℤ)≤512000))) (le_refl _))
  have sel:((selected46 f).card:ℤ)≤45000:=by rw [selected46_card];clear * - hq;omega
  have hpass:UnifiedPayer42.AffinePassFor f den.natDegree false:=
   UnifiedPayer42.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
    (by rw [← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) common
  exact UnifiedPayer42.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
   (UnifiedPayer42.surplus_of_affine hq f wfLo height cap den red hpass)
 have raw:=beta_direct_tall52 data G F (by clear * - low52;omega) p0 m21 capD J
  (fun i k b t=> by
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (hit_shallowOnes45 d i k G.middle a (by clear * - b;omega))
   ·exact Finset.mem_union_left _ (hit_thinTwos46 d i k G.middle a b)) J₄
   (fun i k a b t c=> Finset.mem_filter.mpr ⟨hit54 d i k G.middle a b c,t⟩)
   (fun i _=> d.primitiveFibre i)
 have exc:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw [nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 rw [hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw
 have common:=raw.trans (sub_le_sub (add_le_add (add_le_add_right
  (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr card) (by decide:(0:ℤ)≤150596)) _) (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr card₄) (by decide:(0:ℤ)≤512000))) (le_refl _))
 have hpass:TallPayer52.AffinePassFor f den.natDegree false:=
  TallPayer52.affinePass_of_common q hq (by clear * - wfLo wfHi;omega) (by clear * - wfLo wfHi;omega)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo plane;omega)
   (by rw [← hthree_eq];exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - wfLo middle38 hthree_eq ev38;omega) (by clear * - wfLo middle38 hthree_eq ev38;omega) common
 exact TallPayer52.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by clear * - h01;omega) S P Az native gap
  (TallPayer52.surplus_of_affine hq f wfLo height cap den red hpass)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end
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
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 5780 else if k=1 then 4212 else if k=2 then 2644 else 1327
def sourceWeight (t v:ℕ):ℕ:=8301749319+502*v - 1568*t
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
def shortBand (WF:ℕ) (k:I→ℕ):Prop:=
 WF<5540066∧1000*(WF-5242874)+1310*(2*orderCount k 0+orderCount k 1)≤304300000+1195*orderCount k 3
theorem sourceWeight_cast (t v:ℕ) (ht:t≤629145):
  (sourceWeight t v:ℤ)=8301749319 - 1568*(t:ℤ)+502*(v:ℤ):=by
 unfold sourceWeight
 rw [Nat.cast_sub (by omega)]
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
   simp [diagonalWidth,gradeCount,hcut]
  have hch:diagonalChargeSum w s n d=gradeCharge w s d:=by
   simp [diagonalChargeSum,diagonalIndexSum,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp [momentsAt,affineMomentAt,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
 ext<;>assumption
private theorem source_rank0:
  rankKerD 5780 1322=39520698531∧localMoment 5780 1322=170382443575570:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
  rankKerD 4212 1322=20169634995∧localMoment 4212 1322=66013168543506:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
  rankKerD 2644 1322=7321631939∧localMoment 2644 1322=16425674994962:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
  rankKerD 1327 1322=1555190900∧localMoment 1327 1322=2188470363451:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
  rankKerD 5780 1321=39494052330∧localMoment 5780 1321=170253318037290:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
  rankKerD 4211 1321=20146325787∧localMoment 4211 1321=65916083151801:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
  rankKerD 2642 1321=7305033567∧localMoment 2642 1321=16376038134618:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
  rankKerD 1324 1321=1546415446∧localMoment 1324 1321=2172593093834:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1322:ℤ)*((T:ℤ)+1) - q*localMoment (depth k) 1322 -
  ((rankKerD (depth k - k) 1321:ℤ)*((T:ℤ) - H+1) -
   q*localMoment (depth k - k) 1321)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0 - c)+n₁*(localCost q T H 1 - c) +
  v*(localCost q T H 3 - c)
private theorem grouped_cost (q T H:ℕ) (k:I→ℕ) (cap: ∀ i,k i≤3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0 - c else 0) +
    (if k i=1 then localCost q T H 1 - c else 0) +
    (if k i=3 then localCost q T H 3 - c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp [c]
 simp only [term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private theorem source_early:
  affineMoments 1048575 1322 7473 1323 =
   ![875826,771894648,0,809389044579276,802711584961496973,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_full:
  affineMoments 1048575 1322 7473 7473 =
   ![9009201,36538412748,0,38313260387158476,192606612168965108898,0,0,0]:=by
 apply extendPairReceipt 1048575 1322 7473 1323 3075 0 1322 0 1323 0 0 (by decide) _ _ source_early
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_moments:
  moments 1048575 1322 7473 =
   (9009201,36538412748,38313260387158476,192606612168965108898):=by
 rw [moments_eq_affineMoments,source_full]
 rfl
private theorem cofactor_early:
  affineMoments 1048575 1321 7468 1322 =
   ![874503,770145642,0,807555081487329,800287085753943039,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_full:
  affineMoments 1048575 1321 7468 7468 =
   ![8996442,36462008114,0,38233144410553736,192074963878494714234,0,0,0]:=by
 apply extendPairReceipt 1048575 1321 7468 1322 3073 0 1321 0 1322 0 0 (by decide) _ _ cofactor_early
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_moments:
  moments 1048575 1321 7468 =
   (8996442,36462008114,38233144410553736,192074963878494714234):=by
 rw [moments_eq_affineMoments,cofactor_full]
 rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*9009201 - q*36538412748) -
  (((T:ℤ)+1)*38313260387158476 - q*192606612168965108898)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W - WF+2)*(((T:ℤ) - H+1)*8996442 - q*36462008114) -
  (((T:ℤ) - H+1)*38233144410553736 - q*192074963878494714234)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=114483046*q
 sourceDimension q T W - cofactorDimension q T H W WF - 2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (tHigh:t≤297191) (lower:0≤ t) (short:1000*t+1310*(2*n₀+n₁)≤304300000+1195*v)
  (gap:308044+2*v≤ t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (8301749319 - 1568*(t:ℤ)+502*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hhigh:(t:ℤ)≤297191:=by exact_mod_cast tHigh
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:308044+2*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have sh:1000*(t:ℤ)+1310*(2*(n₀:ℤ)+(n₁:ℤ))≤304300000+1195*(v:ℤ):=by exact_mod_cast short
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num [margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only [hl,hhigh,hg,hn₀,hn₁,hv,sh]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (tHigh:t≤297191) (lower:0≤ t) (short:1000*t+1310*(2*n₀+n₁)≤304300000+1195*v)
  (gap:308044+2*v≤ t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using endpoint_positive q hq false t n₀ n₁ v tHigh lower short gap
 have p1:0<M (42*q):=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   endpoint_positive q hq true t n₀ n₁ v tHigh lower short gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ) - H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have h₀:0≤42*(q:ℤ) - H:=by clear * - height;omega
 have h₁:0≤(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by clear * - hq;omega
 have hR:0<(42*(q:ℤ) - H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)∨0<42*(q:ℤ) - H by clear * - height h₀ hp;omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw [eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem source_linear (W q T:ℕ) (hW:1048575*7472≤ W) (r:q*7472≤ T+1):
  (linearDimension 1048575 W 1322 q T 7472 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 1322 q T 7472 1 (by decide) (by decide) hW r
 dsimp only at h
 rw [source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤ W) (hT:H≤ T)
  (hW:1048575*7467≤ W - WF) (r:q*7467≤ T - H+1):
  (linearDimension 1048575 (W - WF) 1321 q (T - H) 7467 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W - WF) 1321 q (T - H) 7467 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw [cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
/-- With the large-gap profile inequality, the source has strictly more
columns than the local tests and the possible multiples of the model. -/
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤ WF) (hl:5242874≤ WF) (hi:WF<5540066) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (short:1000*(WF-5242874)+1310*(2*orderCount k 0+orderCount k 1)≤304300000+1195*orderCount k 3)
  (gap:308044+2*orderCount k 3≤ WF - 5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF - 5242874) (orderCount k 3)
  let T:=114483046*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 1322 q T)) +
    Fintype.card (TotalSlots wY (W - WF) 1321 q (T - H) 7467) <
   Fintype.card (TotalSlots wY W 1322 q T 7472) +
    ∑ i,Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H)):=by
 dsimp only
 let W:=sourceWeight (WF - 5242874) (orderCount k 3)
 let T:=114483046*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1322 q T)) +
   Fintype.card (TotalSlots wY (W - WF) 1321 q (T - H) 7467) <
  Fintype.card (TotalSlots wY W 1322 q T 7472) +
   ∑ i,Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H))
 have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*7472≤ W:=by dsimp [W,sourceWeight];omega
 have hcW:1048575*7467≤ W - WF:=by dsimp [W,sourceWeight];omega
 have hWF:WF≤ W:=by omega
 have hsT:q*7472≤ T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*7467≤ T - H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 1322 q T):ℤ) -
     Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H)):=by
  have hd:depth (k i)≤5780:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(1322+2*depth (k i))≤ T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1321+2*(depth (k i) - k i))≤ T - H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=seeds_exact _ _ _ _ hrs
  have b:=seeds_exact _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only [a,b]
 have low:=(linearDimension_bounds 1048575 W 1322 q T 7472 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W - WF) 1321 q (T - H) 7467 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF - 5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) short gap
 rw [Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W - WF) 1321 q (T - H) 7467 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 1322 q T 7472 1:ℤ):=by
  rw [source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
   grouped_cost q T H k cap]
  unfold margin at hp
  dsimp only [T]
  linarith only [hp]
 simp only [hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1322 q T)) +
   Fintype.card (TotalSlots 1048575 (W - WF) 1321 q (T - H) 7467) <
  Fintype.card (TotalSlots 1048575 W 1322 q T 7472) +
   ∑ i,Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end
section
/-! Fit-profile identities for the Large depths from the Astra 4
round-three analysis, using the pinned definition of `G_val`. -/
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
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem third_filter (k:I→ℕ) (Az:Finset I) (forced: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only [Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem gap_eq_charge (WF:ℕ) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ) - 1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤ k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤ k i then 5 else 0) - (if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw [hsum,show ((wY - 1:ℕ):ℤ)=1048574 by decide]
 ring
/-- The fitted order-zero and order-one counts are bounded by their global
counts. This gives the profile inequality used in the column surplus. -/
theorem profile_room (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1478581≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:66601≤ G_val WF k Az):
  308044+2*orderCount k 3≤ WF - 5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3 - (if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num [charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ) - 4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   sum_indicator,third_filter k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw [gap_eq_charge,hsum] at gap
 omega
theorem fit_load (WF:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1478581≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:66601≤ G_val WF k Az):
  sourceWeight (WF - 5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   9992 - 1568*charge (k i)+(if k i=3 then 502 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num [charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   9992*(Az.card:ℤ) - 1568*(∑ i∈Az,charge (k i))+502*(orderCount k 3:ℤ):=by
  rw [Nat.cast_sum]
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_indicator,third_filter k Az forced,orderCount]
  ring
 have hW:=sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
 rw [gap_eq_charge] at gap
 omega
/-- Order surplus at the four Large depths, summed on an actual fit set. -/
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 1322≤ ord i):
  9992*(Az.card:ℤ)+(-246:ℤ)*(∑ i∈Az,charge (k i))+502*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):9992+(-246:ℤ)*charge (k i)+(if k i=3 then 502 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1322:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num [charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  sum_indicator,third_filter k Az forced] at h
 rw [orderCount,mul_comm 9992 (Az.card:ℤ),mul_comm 502]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v≤68460)
  (hW:W≤ sourceWeight (WF - 5242874) v+1322*(WF - (wY - 1))):
  W≤13880980839:=by
 change W≤ sourceWeight (WF - 5242874) v+1322*(WF - 1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤ sourceWeight (WF - 5242874) (orderCount k 3)+1322*(WF - (wY - 1)))
  (bounded:66601≤G_val WF k Az)
  (hord:9992*(Az.card:ℤ)+(-246:ℤ)*(∑ i∈Az,charge (k i))+502*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ) - (∑ i∈Az,(ord i:ℤ))+2*(4996:ℤ)*((Az.card:ℤ) - 1478581) ≤
   88046522:=by
 have hg:=bounded
 rw [gap_eq_charge] at hg
 have hWs:=sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
 change W≤_+1322*(WF - 1048574) at hW
 omega
