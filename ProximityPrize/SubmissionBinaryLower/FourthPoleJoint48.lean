import ProximityPrize.SubmissionBinaryLower.BlockFourthPoleDuoCount50
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
theorem choose_shift [Fintype K] (t c:K[X]) (tn:t≠0) (room:t.natDegree< Fintype.card K)
  (pr:∀g:K[X],g∣t→ g∣c→ g∣c.derivative→IsUnit g):
  ∃e:K[X],e.derivative=1∧IsCoprime t (c+e*c.derivative):=by
 let f:=fun z:K=>c+(X+C z)*c.derivative
 let b:=fun z:K=>EuclideanDomain.gcd t (f z)
 have bt (z:K):b z∣t:=EuclideanDomain.gcd_dvd_left _ _
 have bf (z:K):b z∣f z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):b z≠0:=ne_zero_of_dvd_ne_zero tn (bt z)
 have cmp (z y:K) (ne:z≠y):IsCoprime (b z) (b y):=by
  let d:=EuclideanDomain.gcd (b z) (b y)
  have l:d∣b z:=EuclideanDomain.gcd_dvd_left _ _
  have r:d∣b y:=EuclideanDomain.gcd_dvd_right _ _
  have eq:f z-f y=C (z-y)*c.derivative:=by unfold f;rw[map_sub];ring
  have div:=dvd_sub (l.trans (bf z)) (r.trans (bf y))
  rw[eq] at div
  have h:IsUnit (C (z-y)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map C
  have cp:IsCoprime d (C (z-y)):=by
   obtain ⟨b,hb⟩:=h.exists_left_inv
   exact ⟨0,b,by rw[zero_mul,zero_add,hb]⟩
  have dc:d∣c.derivative:=cp.dvd_of_dvd_mul_left div
  have d0:d∣c:=(dvd_add_left (dvd_mul_of_dvd_right dc (X+C z))).mp (l.trans (bf z))
  exact EuclideanDomain.gcd_isUnit_iff.mp (pr _ (l.trans (bt z)) d0 dc)
 have H: ∃z:K,IsCoprime t (f z):=by
  by_contra! h
  have pos (z:K):1≤(b z).natDegree:=by
   by_contra! d
   apply h z
   apply EuclideanDomain.gcd_isUnit_iff.mp
   apply isUnit_iff_degree_eq_zero.mpr
   change degree (b z)=0
   rw[degree_eq_natDegree (nz z),show (b z).natDegree=0 by omega]
   rfl
  have dv:(∏z:K,b z)∣t:=
   Finset.prod_dvd_of_coprime (fun z _ y _ h=>cmp z y h) (fun z _=>bt z)
  have cap:=natDegree_le_of_dvd dv tn
  rw[natDegree_prod _ _ (fun z _=>nz z)] at cap
  have count:=(Finset.sum_le_sum (s:=Finset.univ) (f:=fun _:K=>1)
   (g:=fun z=> (b z).natDegree) (fun z _=>pos z)).trans cap
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Nat.cast_id] at count
  exact room.not_ge count
 obtain ⟨z,hz⟩:=H
 exact ⟨X+C z,by simp,hz⟩
structure Shape (t:K[X]) (F:ContactPoly K):Prop where
 relief50: ∃H,Relief50 t (F.coeff 0) (F.coeff 1) H
 th:Taper t (F.coeff 1) 0
 tf:Taper t (F.coeff 0) 1
 high: ∀k:ℕ,k≠0→ t^2∣(F.coeff 1).coeff k
 pr: ∀g:K[X],g∣t→ g∣(F.coeff 1).coeff 0→ g∣((F.coeff 1).coeff 0).derivative→IsUnit g
theorem point [Fintype K] (t:K[X]) (F:ContactPoly K) (s J:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K) (shape:Shape t F):
  ∃T:BiPoly K →ₗ[K] (Col50 s J t.natDegree→ K), ∀G:ContactPoly K,
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   (∀j,(G.coeff j).natDegree≤ J-j) →
   ∀Q:BiPoly K,Q=F.resultant G 1 s→Q.natDegree≤ J+4*s→T Q=0 →
   C (t^(4*s))∣Q:=by
 obtain ⟨e,de,cop⟩:=choose_shift _ _ mon.ne_zero room shape.pr
 refine ⟨equations50 e t s J,?_⟩
 intro G sj even fd gd df dg td Q eq cap zero
 have fx:dXBi (F.coeff 0)=0:=by
  simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 0) df
 obtain ⟨H,hs⟩:=shape.relief50
 exact tests50 e t s J mon de _ _ H Q (by rw[eq];exact even_flow F G s fd gd df dg even)
  fx (proj_coprime _ _ _ shape.high cop) cap
  (by rw[eq];exact Taper.res _ _ _ _ sj shape.th shape.tf td) even sj hs
   (fun n hn=>by rw[eq];exact hs.res hn sj td) zero
end Fixed
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
open Tangent47
theorem gate [Fintype K] (t:K[X]) (F:ContactPoly (Polynomial K)) (s J top:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K)
  (z:Fin (top+1)↪K) (shape:∀i,Shape t (evalZContact F (z i))):
  ∃T:BiPoly (Polynomial K) →ₗ[K] (Fin (top+1)×Col50 s J t.natDegree→ K),
   ∀G:ContactPoly (Polynomial K),
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   totalDegree G≤ J →
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
   Q.natDegree≤ J+4*s→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
   T Q=0→ C ((t^(4*s)).map C)∣Q:=by
 have plan:=fun i:Fin (top+1)=>point t (evalZContact F (z i)) s J mon room (shape i)
 refine ⟨LinearMap.pi (fun i:Fin (top+1)×Col50 s J t.natDegree=>
  (LinearMap.proj i.2).comp ((plan i.1).choose.comp (specL (z i.1)))),?_⟩
 intro G sj even fd gd df dg td Q eq cap zm zero
 refine interpolate z Q _ (fun k i=>by rw[Fintype.card_fin];exact Nat.lt_succ_of_le (zm k i)) ?_
 intro i
 refine (plan i).choose_spec (evalZContact G (z i)) sj even
  (natDegree_map_le.trans fd) (natDegree_map_le.trans gd) (sd_d _ _ df) (sd_d _ _ dg)
  ?_ (specialize Q (z i)) (by rw[eq,spec_res]) (natDegree_map_le.trans cap) ?_
 ·intro j
  rw[evalZContact,coeff_map,Polynomial.coe_mapRingHom]
  refine natDegree_map_le.trans ?_
  by_cases h:G.coeff j=0
  ·simp[h]
  have:=totalCap_coeff (totalDegree_le.mp td) j h
  omega
 ·ext v
  exact congrFun zero (i,v)
theorem twos50 (n:ℕ):(∑k∈Finset.range (2*n),(k+1)/2)=n*n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 2*(n+1)=2*n+2 by omega,Finset.sum_range_add,ih]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw[show (2*n+0+1)/2=n by omega,show (2*n+1+1)/2=n+1 by omega]
  ring
theorem eights50 (n:ℕ):(∑k∈Finset.range (8*n),(k+1)/8)+3*n=4*n*n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 8*(n+1)=8*n+8 by omega,Finset.sum_range_add]
  have v:(∑k∈Finset.range 8,(8*n+k+1)/8)=8*n+1:=by
   simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
   omega
  rw[v]
  nlinarith only[ih]
theorem col_count (d:ℕ):Fintype.card (Col50 2200 13537 d)=76761722*d:=by
 unfold Col50
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,←Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*2200-steps50 2200 13537 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (13538+(7480+(3+1317))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 13538,f k)=13538*4400:=by
  calc
   _ = ∑_∈Finset.range 13538,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f steps50 bonus50;omega
   _=_:=by simp
 have mid3:(∑k∈Finset.range 3,f (13538+(7480+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f steps50 bonus50;omega
 have last:(∑k∈Finset.range 1317,f (13538+(7480+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  unfold f steps50 bonus50;omega
 have rest:(∑k∈Finset.range 7480,(f (13538+k)+(k+1)/2+(k+1-2216)/8))=7480*4400:=by
  calc
   _ = ∑_∈Finset.range 7480,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f steps50 bonus50;omega
   _=_:=by simp
 have ee:(∑k∈Finset.range 7480,(k+1-2216)/8)+3*658=4*658*658:=by
  rw[show 7480=2216+8*658 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2216)
   (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
  simp only[show ∀k,2216+k+1-2216=k+1 by intro k;omega]
  exact eights50 658
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at rest
 have tt:(∑k∈Finset.range 7480,(k+1)/2)=3740*3740:=twos50 3740
 omega
end Fixed
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Mandatory
section
def Order (R:K[X]) (P:BiPoly K) (n:ℕ) := ∀k,R^(n-k)∣P.coeff k
theorem low_dvd (P Q:K[X][X]) (d k:ℕ) (r:K[X]) (pl:∀i,i<d → P.coeff i=0)
  (lo:∀i,i<k → r∣Q.coeff i) :
  r∣(P*Q).coeff (d+k)-P.coeff d*Q.coeff k:=by
 have mem:(d,k)∈_root_.Finset.HasAntidiagonal.antidiagonal (d+k):=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
 rw[coeff_mul,←Finset.sum_erase_eq_sub (f:=fun i:ℕ×ℕ => P.coeff i.1*Q.coeff i.2) mem]
 apply Finset.dvd_sum
 intro i e
 obtain ⟨ne,en⟩:=Finset.mem_erase.mp e
 have eq:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp en
 by_cases h:i.1<d
 ·rw[pl _ h,zero_mul]
  exact dvd_zero _
 apply dvd_mul_of_dvd_right
 apply lo
 by_contra! h2
 exact ne (Prod.ext (by omega) (by omega))
theorem flow_order (H F V:BiPoly K) (R:K[X]) (n k:ℕ)
  (fl:H*dXBi V=F*V.derivative) (fz:F.coeff 0=0)
  (F1:F.coeff 1=(H.coeff 0).derivative)
  (low:∀i,i<k → R^(n-i)∣V.coeff i) :
  R^(n-k)∣(H.coeff 0)*(V.coeff k).derivative-
   (H.coeff 0).derivative*(V.coeff k*k):=by
 have hh:=low_dvd H (dXBi V) 0 k (R^(n-k)) (by simp) (fun i ei=>by
  obtain ⟨U,hu⟩:=low i ei
  rw[coeff_dXBi,hu,derivative_mul,derivative_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
   (pow_dvd_pow _ (by omega:n-k≤ n-i-1)) _) _) _)
   (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _))
 have ff:=low_dvd F (X*V.derivative) 1 k (R^(n-k)) (fun i hi=>by rwa [show i=0 by omega])
  (fun i ei=>by
   rw[euler_Y]
   exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega:n-k≤ n-i)).trans (low i ei)) _)
 rw[zero_add,coeff_dXBi,fl] at hh
 rw[show F*(X*V.derivative)=X*(F*V.derivative) by ring,
  show 1+k=k+1 by omega,coeff_X_mul,euler_Y,F1] at ff
 have e:=dvd_sub ff hh
 rw[sub_sub_sub_cancel_left] at e
 exact e
theorem odd_step (R B v:K[X]) (j k:ℕ) (rn:R≠0)
  (cop:IsCoprime R (R*B).derivative)
  (fl:R^(j+1)∣(R*B)*v.derivative-(R*B).derivative*(v*k))
  (prior:R^j∣v) (odd:j%2≠k%2):R^(j+1)∣v:=by
 obtain ⟨w,rfl⟩:=prior
 have e:R*(R^j).derivative=(j:K[X])*R^j*R.derivative:=by
  cases j with
  | zero => simp
  | succ i =>
   rw[derivative_pow,Nat.succ_sub_one,pow_succ,map_natCast]
   ring
 have h:(R*B)*(R^j*w).derivative-(R*B).derivative*(R^j*w*k)=
   R^j*(R*(B*w.derivative-(j:K[X])*B.derivative*w)+
    (R*B).derivative*w*((j:K[X])-k)):=by
  rw[derivative_mul (f:=R^j),derivative_mul (f:=R)]
  linear_combination B*w*e
 rw[h,pow_succ] at fl
 have div:=(mul_dvd_mul_iff_left (pow_ne_zero _ rn)).mp fl
 have d:=(dvd_add_right (dvd_mul_right _ _)).mp div
 rw[CharTwo.natCast_eq_mod j,CharTwo.natCast_eq_mod k] at d
 have eq: ((j%2:ℕ):K[X])-((k%2:ℕ):K[X])=1:=by
  rcases (show (j%2=1∧k%2=0)∨(j%2=0∧k%2=1) by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
   rw[a,b]<;>simp[CharTwo.neg_eq]
 rw[eq,mul_one] at d
 rw[pow_succ]
 exact mul_dvd_mul (dvd_refl _) (cop.dvd_of_dvd_mul_left d)
end
section
abbrev Box (n d:ℕ):=(Σ p:Fin n,Fin (2*p.val+1)) × Fin d
theorem count (n d:ℕ):Fintype.card (Box n d)=n^2*d:=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>2*i+1)]
 congr 1
 induction n with
 | zero => simp
 | succ n ih =>rw[Finset.sum_range_succ,ih];ring
def record (R:K[X]) (n:ℕ) : BiPoly K →ₗ[K] (Box n R.natDegree→ K) where
 toFun Q a:=(Q.coeff (2*a.1.1.val-a.1.2.val)%ₘ(R^(a.1.2.val+1))).coeff
  (a.1.2.val*R.natDegree+a.2.val)
 map_add' P Q:=by funext i;simp only[coeff_add,add_modByMonic,Pi.add_apply]
 map_smul' c Q:=by
  funext i
  simp only[Polynomial.coeff_smul,smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
theorem even_step (R:K[X]) (n j k:ℕ) (Q:BiPoly K) (m:Monic R)
  (test:record R n Q=0) (jk:j+k<2*n) (e:j%2=k%2)
  (div:R^j∣Q.coeff k):R^(j+1)∣Q.coeff k:=by
 let V:=Q.coeff k%ₘ(R^(j+1))
 have prior:R^j∣V:=by
  unfold V
  rw[modByMonic_eq_sub_mul_div,pow_succ]
  exact dvd_sub div (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
 have vs:∀i,j*R.natDegree ≤ i → i<(j+1)*R.natDegree → V.coeff i=0:=by
  intro i hi lo
  let a:Fin n:=⟨(j+k)/2,by omega⟩
  let b:Fin (2*a.val+1):=⟨j,by dsimp[a];omega⟩
  let c:Fin R.natDegree:=⟨i-j*R.natDegree,by rw[Nat.succ_mul] at lo;omega⟩
  have H:=congrFun test (⟨a,b⟩,c)
  change (Q.coeff (2*((j+k)/2)-j)%ₘ(R^(j+1))).coeff (j*R.natDegree+(i-j*R.natDegree))=0 at H
  rw[Nat.add_sub_of_le hi,show 2*((j+k)/2)-j=k by omega] at H
  exact H
 apply (modByMonic_eq_zero_iff_dvd (m.pow (j+1))).mp
 change V=0
 by_contra vn
 have hd:degree V< degree (R^(j+1)):= degree_modByMonic_lt _ (m.pow _)
 rw[degree_eq_natDegree vn,degree_eq_natDegree (m.pow _).ne_zero,Nat.cast_lt,natDegree_pow] at hd
 have ld:=natDegree_le_of_dvd prior vn
 rw[natDegree_pow] at ld
 exact leadingCoeff_ne_zero.mpr vn (vs _ ld hd)
theorem euler (H F V:BiPoly K) (R:K[X]) (n:ℕ)
  (fl:H*dXBi V=F*V.derivative) (fz:F.coeff 0=0)
  (F1:F.coeff 1=(H.coeff 0).derivative)
  (hf:R∣H.coeff 0) (cop:IsCoprime R (H.coeff 0).derivative)
  (m:Monic R) (test:record R n V=0):Order R V (2*n):=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  have foc:=flow_order H F V R (2*n) k fl fz F1 ih
  obtain ⟨B,hb⟩:=hf
  rw[hb] at cop foc
  have go (j:ℕ) (hj:j≤2*n-k):R^j∣V.coeff k:=by
   induction j with
   | zero => rw[pow_zero];exact one_dvd _
   | succ j ih =>
    have prev:=ih (by omega)
    by_cases e:j%2=k%2
    ·exact even_step R n j k V m test (by omega) e prev
    exact odd_step R B _ j k m.ne_zero cop ((pow_dvd_pow _ hj).trans foc) prev e
  exact go _ le_rfl
end
end Mandatory
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Mandatory
section
open Tangent47 B6402MissedFibres
def translated (P:K[X]):BiPoly K →ₗ[K] BiPoly K where
 toFun Q:=taylor P Q
 map_add' Q V:=by rw[map_add]
 map_smul' c Q:=by
  simp only[taylor_apply,RingHom.id_apply,Algebra.smul_def]
  change (C (C c)*Q).comp _=C (C c)*_
  rw[mul_comp,C_comp]
theorem local_order (R P:K[X]) (F:ContactPoly K) (Q:BiPoly K) (n:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0)
  (onF:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative)
  (fl:flow (F.coeff 0) (F.coeff 1) Q=0)
  (m:Monic R) (hf:R∣(F.coeff 1).eval P) (cop:IsCoprime R ((F.coeff 1).eval P).derivative)
  (test:record R n (taylor P Q)=0):Order R (taylor P Q) (2*n):=by
 let f:=F.coeff 0
 let h:=F.coeff 1
 let Z₁:=X+C P
 have inv:dXBi h+f.derivative=0:=by
  simpa [h,f,coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 1) df
 have fy:f.derivative=dXBi h:=(eq_neg_of_add_eq_zero_right inv).trans (CharTwo.neg_eq _)
 have hy:h.derivative=0:=by
  have e:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
  have z:dXBi (0:BiPoly K)=0:=by ext j;simp[coeff_dXBi]
  simpa [h,coeff_contactDeriv,e,z] using congrArg (fun p:ContactPoly K=>p.coeff 2) df
 have e0 (G:BiPoly K):(G.comp Z₁).coeff 0=G.eval P:=by
  rw[coeff_zero_eq_eval_zero,eval_comp]
  simp[Z₁]
 let hs:=h.comp Z₁
 let fs:=f.comp Z₁+hs*C P.derivative
 have gen:fs.derivative=dXBi hs:=by
  unfold fs hs
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero,derivative_comp,
   derivative_comp,hy,zero_comp,mul_zero,zero_mul,add_zero,fy,dcomp,hy,zero_comp,zero_mul,add_zero]
  simp[Z₁]
 have lift:h*dXBi Q=f*Q.derivative:=
  (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
 have ge:hs*dXBi (taylor P Q)=fs*(taylor P Q).derivative:=by
  have hZ:dXBi Z₁=C P.derivative:=by rw[show Z₁=X+C P from rfl,dXBi_add,dxX,dxC,zero_add]
  have zY:Z₁.derivative=1:=by simp[Z₁]
  unfold fs hs
  rw[taylor_apply,dcomp,derivative_comp,hZ,zY,one_mul,mul_add,←mul_comp,lift,mul_comp]
  ring
 have hc:hs.coeff 0=h.eval P:=e0 h
 refine euler hs fs (taylor P Q) R n ge ?_ ?_ (by rw[hc];exact hf) (by rw[hc];exact cop) m test
 ·rw[show fs=f.comp Z₁+hs*C P.derivative from rfl,coeff_add,coeff_mul_C,e0,hc]
  change (F.coeff 0).eval P+(F.coeff 1).eval P*P.derivative=0
  rw[onF,CharTwo.add_self_eq_zero]
 ·have hh:=congrArg (fun W:BiPoly K=>W.coeff 0) gen
  simpa only [coeff_dXBi,coeff_derivative,Nat.cast_zero,zero_add,mul_one] using hh
end
section
def scale (Q:BiPoly K) (B:K[X]) (J:ℕ):BiPoly K:=
 C (B^(J-Q.natDegree))*Q.scaleRoots B
theorem scale_coeff (Q:BiPoly K) (B:K[X]) (J k:ℕ) (qd:Q.natDegree≤ J):
  (scale Q B J).coeff k=Q.coeff k*B^(J-k):=by
 rw[scale,coeff_C_mul,coeff_scaleRoots]
 by_cases h:k≤ Q.natDegree
 ·rw[mul_left_comm,←pow_add,show J-Q.natDegree+(Q.natDegree-k)=J-k by omega]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),zero_mul,mul_zero,zero_mul]
theorem scale_shift (Q:BiPoly K) (B P:K[X]) (J:ℕ) (qd:Q.natDegree≤ J) (bn:B≠0):
  scale (taylor P Q) B J=taylor (B*P) (scale Q B J):=by
 apply eq_of_infinite_eval_eq
 have inj:Function.Injective (fun b:K[X]=>B*b):=fun _ _ h=>mul_left_cancel₀ bn h
 apply (Set.infinite_range_of_injective inj).mono
 rintro _ ⟨b,rfl⟩
 change (scale (taylor P Q) B J).eval (B*b)=(taylor (B*P) (scale Q B J)).eval (B*b)
 rw[taylor_apply (B*P),eval_comp,eval_add,eval_X,eval_C,←mul_add,
  scale,scale,eval_mul,eval_mul,eval_C,eval_C,
  scaleRoots_eval_mul,scaleRoots_eval_mul,natDegree_taylor,
  taylor_apply,eval_comp,eval_add,eval_X,eval_C]
theorem translate_sum (Q:BiPoly K) (A:K[X]) (J k:ℕ) (qd:Q.natDegree≤ J):
  (taylor A Q).coeff k=∑i∈Finset.range (J+1),(i.choose k:K[X])*Q.coeff i*A^(i-k):=by
 conv_lhs=> rw[Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le qd)]
 simp only[map_sum,finset_sum_coeff]
 apply Finset.sum_congr rfl
 intro i _
 rw[C_mul_X_pow_eq_monomial,taylor_coeff,hasseDeriv_monomial,eval_monomial]
theorem translate (Q:BiPoly K) (A R:K[X]) (n:ℕ) (dv:R∣A) (ord:Order R Q n):
  Order R (taylor A Q) n:=by
 intro k
 rw[translate_sum _ _ _ _ le_rfl]
 refine Finset.dvd_sum fun i _=>?_
 have h:=mul_dvd_mul (dvd_mul_of_dvd_right (ord i) (i.choose k:K[X])) (pow_dvd_pow_of_dvd dv (i-k))
 rw[←pow_add] at h
 exact (pow_dvd_pow _ (by omega:n-k≤ n-i+(i-k))).trans h
theorem transport (Q:BiPoly K) (A B R P:K[X]) (J n:ℕ) (qd:Q.natDegree≤ J)
  (cop:IsCoprime R B) (dv:R∣A-B*P):
  Order R (taylor P Q) n↔Order R (taylor A (scale Q B J)) n:=by
 by_cases bn:B=0
 ·have u:IsUnit R:=cop.isUnit_of_dvd (by rw[bn];exact dvd_zero _)
  exact ⟨fun _ k=>(u.pow _).dvd,fun _ k=>(u.pow _).dvd⟩
 have cap:(taylor P Q).natDegree≤ J:=by rwa [natDegree_taylor]
 constructor
 ·intro h
  have H:Order R (scale (taylor P Q) B J) n:=by
   intro k
   rw[scale_coeff _ _ _ _ cap]
   exact dvd_mul_of_dvd_left (h k) _
  rw[scale_shift _ _ _ _ qd bn] at H
  simpa only [taylor_taylor,sub_add_cancel] using translate _ _ _ _ dv H
 intro h
 have H:=translate _ _ _ _ (dvd_sub_comm.mp dv) h
 rw[taylor_taylor,sub_add_cancel,←scale_shift _ _ _ _ qd bn] at H
 intro k
 have e:=H k
 rw[scale_coeff _ _ _ _ cap] at e
 exact cop.pow.dvd_of_dvd_mul_right e
end
section
def Cap (P:K[X][X]) (n:ℕ):= ∀i,(P.coeff i).natDegree≤ n
theorem Cap.iff (P:K[X][X]) (n:ℕ):
  Cap P n↔(Bivariate.swap P).natDegree≤ n:=by
 refine ⟨Graph.swap_bd P n,?_⟩
 intro h i
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[←Graph.swap_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
theorem Cap.mul {P Q:K[X][X]} {m n:ℕ} (p:Cap P m) (q:Cap Q n):Cap (P*Q) (m+n):=by
 rw[Cap.iff,map_mul]
 exact natDegree_mul_le.trans (Nat.add_le_add ((Cap.iff _ _).mp p) ((Cap.iff _ _).mp q))
theorem Cap.pow {P:K[X][X]} {m:ℕ} (p:Cap P m) (n:ℕ):Cap (P^n) (n*m):=by
 rw[Cap.iff,map_pow,natDegree_pow]
 exact Nat.mul_le_mul_left _ ((Cap.iff _ _).mp p)
def twist (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k:ℕ):=
 ∑i∈Finset.range (J+1),(i.choose k:K[X][X])*
  (Q.coeff i*B^(J-i))*A^(i-k)
theorem twist_cap (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k top H:ℕ)
  (qc:∀i,Cap (Q.coeff i) top) (ac:Cap A H) (bc:Cap B H):
  Cap (twist Q A B J k) (top+J*H):=by
 intro l
 rw[twist,finset_sum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro i hi
 replace hi:=Finset.mem_range.mp hi
 have ncap:Cap (i.choose k:K[X][X]) 0:=by rw[Cap.iff,map_natCast,natDegree_natCast]
 have e:=(ncap.mul ((qc i).mul (bc.pow (J-i)))).mul (ac.pow (i-k)) l
 apply e.trans
 rw[zero_add,add_assoc,←Nat.add_mul]
 exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
theorem twist_eval (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k:ℕ) (z:K)
  (qd:Q.natDegree≤ J):
  (twist Q A B J k).map (evalRingHom z) =
   (taylor (A.map (evalRingHom z)) (scale (specialize Q z) (B.map (evalRingHom z)) J)).coeff k:=by
 have qs:(specialize Q z).natDegree≤ J:=natDegree_map_le.trans qd
 have h:(scale (specialize Q z) (B.map (evalRingHom z)) J).natDegree≤ J:=
  (natDegree_C_mul_le _ _).trans (by rw[natDegree_scaleRoots];exact qs)
 rw[twist,Polynomial.map_sum,translate_sum _ _ J _ h]
 apply Finset.sum_congr rfl
 intro i _
 rw[scale_coeff _ _ _ _ qs,spec_coeff]
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast]
theorem mix {ι:Type*} [Fintype ι] (z:ι↪K) (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J n top H:ℕ)
  (qc:∀i,Cap (Q.coeff i) top) (ac:Cap A H) (bc:Cap B H)
  (qd:Q.natDegree≤ J) (size:top+J*H< Fintype.card ι)
  (R:K[X]) (P:ι→ K[X])
  (cop:∀i,IsCoprime R (B.map (evalRingHom (z i))))
  (center:∀i,R∣A.map (evalRingHom (z i))-B.map (evalRingHom (z i))*P i)
  (ord:∀i,Order R (taylor (P i) (specialize Q (z i))) n):
  ∀w:K,∀p:K[X],IsCoprime R (B.map (evalRingHom w)) →
   R∣A.map (evalRingHom w)-B.map (evalRingHom w)*p →
   Order R (taylor p (specialize Q w)) n:=by
 intro w p hc eq
 apply (transport (specialize Q w) _ _ _ _ J _ (natDegree_map_le.trans qd) hc eq).mpr
 intro k
 rw[←twist_eval _ _ _ _ _ _ qd]
 have tdiv:(R^(n-k)).map C∣twist Q A B J k:=by
  rw[Fixed.reconstruction z _ (fun j=>(twist_cap Q A B J k top H qc ac bc j).trans_lt size)]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  have d:=(transport (specialize Q (z i)) _ _ _ _ J n (natDegree_map_le.trans qd) (cop i) (center i)).mp (ord i) k
  rw[←twist_eval _ _ _ _ _ _ qd] at d
  obtain ⟨V,h⟩:=d
  rw[h,Polynomial.map_mul]
  exact dvd_mul_right _ _
 obtain ⟨V,v⟩:=tdiv
 rw[v,Polynomial.map_mul,Polynomial.map_map]
 have e:(evalRingHom w).comp C=RingHom.id K:=by ext x;simp
 rw[e,Polynomial.map_id]
 exact dvd_mul_right _ _
end
end Mandatory
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres Tangent47
section
abbrev Tri (K:Type) [Field K]:=BiPoly (Polynomial K)
theorem divider (t:K[X]) (tn:t≠0):
  ∃f:Tri K →ₗ[K] Tri K,∀Q:Tri K,C (t.map C)∣Q→Q=C (t.map C)*f Q:=by
 let L:Tri K:=C (t.map C)
 have ln:L≠0:=C_ne_zero.mpr ((Polynomial.map_eq_zero_iff C_injective).not.mpr tn)
 let m:Tri K →ₗ[K] Tri K:=
  {toFun:=fun Q=>L*Q
   map_add':=fun _ _=>mul_add _ _ _
   map_smul':=fun c Q=>mul_smul_comm c L Q }
 have inj:Function.Injective m:=fun _ _ h=>mul_left_cancel₀ ln h
 obtain ⟨f,e⟩:=m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
 refine ⟨f,?_⟩
 rintro Q ⟨V,rfl⟩
 have E:=LinearMap.congr_fun e V
 change f (C (t.map C)*V)=V at E
 rw[E]
theorem spec_multiple (Q R:Tri K) (z:K) (t:K[X])
  (e:Q=C (t.map C)*R):specialize Q z=C t*specialize R z:=by
 rw[e,specialize,Polynomial.map_mul,map_C,Polynomial.coe_mapRingHom,Polynomial.map_map]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext x;simp
 rw[h,Polynomial.map_id]
 rfl
theorem subflow (h f Q:BiPoly K) (t:K[X]) (tn:t≠0) (td:t.derivative=0)
  (fl:flow f h (C t*Q)=0):flow f h Q=0:=by
 rw[flow,dXBi_mul,dxC,td,map_zero,zero_mul,zero_add,derivative_C_mul] at fl
 rw[flow]
 apply mul_left_cancel₀ (C_ne_zero.mpr tn)
 rw[mul_zero]
 linear_combination fl
theorem reduced_flow (F G:ContactPoly (Polynomial K)) (s:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s)
  (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0)
  (t:K[X]) (tn:t≠0) (R:Tri K) (e:F.resultant G 1 s=C ((t^(4*s)).map C)*R)
  (z:K):flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize R z)=0:=by
 have E:=spec_flow F G s hF hG dF dG even z
 rw[spec_multiple _ R z _ e] at E
 exact subflow _ _ _ _ (pow_ne_zero _ tn)
  (by rw[show 4*s=2*(2*s) by omega];exact Fixed.even_pow _ _) E
end
namespace Mandatory
section
structure Center (R:K[X]) (A B:K[X][X]) (F:ContactPoly (Polynomial K)) (z:K) (P:K[X]):Prop where
 cop:IsCoprime R (B.map (evalRingHom z))
 center:R∣A.map (evalRingHom z)-B.map (evalRingHom z)*P
 hf:R∣((evalZContact F z).coeff 1).eval P
 unit:IsCoprime R (((evalZContact F z).coeff 1).eval P).derivative
 contact:((evalZContact F z).coeff 0).eval P=((evalZContact F z).coeff 1).eval P*P.derivative
theorem gate (R:K[X]) (F:ContactPoly (Polynomial K)) (A B:K[X][X])
  (n J top H:ℕ)
  (mon:Monic R) (ac:Cap A H) (bc:Cap B H)
  (z:Fin (top+J*H+1)↪K) (pc:∀i,∃P,Center R A B F (z i) P):
  ∃T:Tri K →ₗ[K] (Fin (top+J*H+1)×Box n R.natDegree→ K),
   ∀Q:Tri K,
   F.natDegree≤1→ contactDeriv F=0 →
   (∀w:K,flow ((evalZContact F w).coeff 0) ((evalZContact F w).coeff 1) (specialize Q w)=0) →
   Q.natDegree≤ J→(∀i,Cap (Q.coeff i) top) →
   T Q=0 → ∀w:K,∀p:K[X],Center R A B F w p →
    Order R (taylor p (specialize Q w)) (2*n):=by
 let P:=fun i=> (pc i).choose
 have Cn (i):Center R A B F (z i) (P i):=(pc i).choose_spec
 refine ⟨LinearMap.pi (fun i:Fin (top+J*H+1)×Box n R.natDegree=>
  (LinearMap.proj i.2).comp ((record R n).comp
   ((translated (P i.1)).comp (Fixed.specL (z i.1))))),?_⟩
 intro Q fd df fl qd qc zero w p hp
 refine mix z Q A B J (2*n) top H qc ac bc qd (by simp) R P
  (fun i=>(Cn i).cop) (fun i=>(Cn i).center) ?_ w p hp.cop hp.center
 intro i
 exact local_order R (P i) (evalZContact F (z i)) _ _
  (natDegree_map_le.trans fd) (sd_d _ _ df) (Cn i).contact (fl _) mon
  (Cn i).hf (Cn i).unit (funext fun b=>congrFun zero (i,b))
theorem Order.dvd (R:K[X]) (P:K[X]) (Q:BiPoly K) (m:ℕ)
  (ord:Order R (taylor P Q) m):R^m∣Q.eval P:=by
 simpa only [Nat.sub_zero,taylor_apply,coeff_zero_eq_eval_zero,eval_comp,
  eval_add,eval_X,eval_C,zero_add] using ord 0
end
section
theorem hit (Q:Tri K) (R:K[X]) (P:K[X]) (x z:K) (y:K[X]) (n:ℕ)
  (xr:X-C x∣R) (fit:P.eval x=y.eval z)
  (ord:Order R (taylor P (specialize Q z)) n):
  ∀k,(X-C x)^(n-k)∣(shiftCol Q y k).map (evalRingHom z):=by
 have div:X-C x∣C (y.eval z)-P:=dvd_iff_isRoot.mpr (by simp[IsRoot,fit])
 have e:=translate (taylor P (specialize Q z)) _ _ n div (fun k=>
  (pow_dvd_pow_of_dvd xr _).trans (ord k))
 rw[taylor_taylor,sub_add_cancel] at e
 intro k
 rw[shiftSpec]
 exact e k
theorem clip_ord (Q:Tri K) (x:K) (y:K[X]) (n:ℕ)
  (div:∀k,((X-C x)^(n-k)).map C∣shiftCol Q y k):OrdGE Q x y n:=by
 intro i k hi
 rw[←lineShiftHom_apply]
 unfold lineShiftHom
 rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((shiftCol Q y k).comp (X+C (C x))).coeff i=0
 apply X_pow_dvd_iff.mp _ i (show i< n-k by omega)
 obtain ⟨U,hu⟩:=div k
 rw[hu,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
  add_sub_cancel_right]
 exact dvd_mul_right _ _
theorem hit_mixed {ι:Type*} [Fintype ι] (z:ι↪K) (Q:Tri K) (R:K[X]) (P:ι→ K[X])
  (x:K) (y:K[X]) (n top J q:ℕ)
  (xr:X-C x∣R) (fit:∀i,(P i).eval x=y.eval (z i))
  (ord:∀i,Order R (taylor (P i) (specialize Q (z i))) n)
  (size:top+q*J< Fintype.card ι) (qd:Q.natDegree≤ J) (yd:y.natDegree≤ q)
  (zz:∀k l,((Q.coeff k).coeff l).natDegree≤ top):
  OrdGE Q x y n:=by
 apply clip_ord
 intro k
 let m:=(Q.coeff k).natDegree+(Q.support.sup (fun i=>(Q.coeff i).natDegree))
 have bd:∀i,(Q.coeff i).natDegree≤ m:=by
  intro i
  by_cases h:Q.coeff i=0
  ·simp[h]
  exact (Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) (mem_support_iff.mpr h)).trans
   (Nat.le_add_left _ _)
 have qc:=(shiftBounds Q y k m top J q qd yd bd zz).2
 rw[Fixed.reconstruction z _ (fun j=>(qc j).trans_lt size)]
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left ?_ _
 obtain ⟨V,h⟩:=hit Q R (P i) x (z i) y n xr (fit i) (ord i) k
 rw[h,Polynomial.map_mul]
 exact dvd_mul_right _ _
theorem multiple_order (Q R:Tri K) (L:K[X][X]) (x:K) (y:K[X]) (n:ℕ)
  (eq:Q=C L*R) (ord:OrdGE R x y n):OrdGE Q x y n:=by
 apply clip_ord
 intro k
 rw[eq,shiftCol,taylor_mul,taylor_C,coeff_C_mul]
 exact dvd_mul_of_dvd_right (shiftClip _ x y k n ord) _
end
end Mandatory
namespace Mandatory
theorem joint_cancel (D I t L H V W:K[X]) (s b:ℕ)
  (it:I∣t) (cop:IsCoprime D I) (hn:H≠0)
  (eq:t^(4*s)*V=H^s*W)
  (fac:H=D*I*L) (free:IsCoprime t L)
  (dD:D^s∣V) (dI:I^(s+2*b)∣V):
  t^(4*s)*I^(2*b)∣W:=by
 obtain ⟨P,hP⟩:=cop.pow.mul_dvd dD dI
 have E:(D*I)^s*(t^(4*s)*I^(2*b)*P)=(D*I)^s*(L^s*W):=by
  rw[fac,hP,mul_pow (D*I),pow_add] at eq
  rw[mul_pow D I] at eq ⊢
  linear_combination eq
 have nd:D*I≠0:=left_ne_zero_of_mul (fac ▸ hn)
 have lift:IsCoprime (t^(4*s)*I^(2*b)) (L^s):=free.pow.mul_left (free.of_isCoprime_of_dvd_left it).pow
 exact lift.dvd_of_dvd_mul_left ⟨P,(mul_left_cancel₀ (pow_ne_zero _ nd) E).symm⟩
theorem raw_pay (z:K) (P D I t L:K[X]) (F G:ContactPoly (Polynomial K)) (s b:ℕ) (Q:Tri K)
  (fd:F.natDegree≤1) (gd:G.natDegree≤ s)
  (onF:evalContact (evalZContact F z) P=0)
  (it:I∣t) (cop:IsCoprime D I) (hn:((evalZContact F z).coeff 1).eval P≠0)
  (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (fac:((evalZContact F z).coeff 1).eval P=D*I*L) (free:IsCoprime t L)
  (dD:Order D (taylor P (specialize Q z)) s)
  (dI:Order I (taylor P (specialize Q z)) (s+2*b)):
  t^(4*s)*I^(2*b)∣evalContact (evalZContact G z) P:=by
 have e:=resultant_on_witness _ (evalZContact G z) P s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) onF
 change ((evalZContact F z).resultant _ 1 s).eval P=_ at e
 rw[←spec_res,spec_multiple _ _ _ _ eq,eval_mul,eval_C] at e
 exact joint_cancel D I t L _ _ _ s b it cop hn e fac free
  (Order.dvd _ _ _ _ dD) (Order.dvd _ _ _ _ dI)
end Mandatory
theorem shift_cap (Q R M:Tri K) (x:K) (y:K[X]) {q h:ℕ}
  (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h Q)
  (qn:Q≠0) (eq:Q=M*R):
  ∀j i,(((lineShiftHom x y R).coeff j).coeff i).natDegree≤ h:=by
 apply B6402LocatorDivision.quotient_seed (lineShiftHom x y Q) (lineShiftHom x y M)
 ·exact (lineShift_eq_zero_iff Q x y).not.mpr qn
 ·rw[eq,map_mul]
 intro j i
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro l hl
 by_contra hn
 have hh:=P64C6Weights.lineShift_weight Q x y q h hp hy i j l hn
 simp only[zero_mul,zero_add,one_mul] at hh
 omega
