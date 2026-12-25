import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
section
private theorem slice_weight {F:ContactPoly (Polynomial K)} {q h:ℕ}
  (hf:mixed q F≤ h) (k:ℕ):WtLE 0 q 1 h (F.coeff k):=by
 intro a b l hc
 let p:=((F.coeff k).coeff b).coeff a
 have hcoeff:p.coeff l≠0:=hc
 have hp:p≠0:=fun e=> hcoeff (by simp[e])
 have lo:=le_natDegree_of_ne_zero hcoeff
 have hi:=(mixed_le_iff q h F).mp hf k b a hp
 change p.natDegree+q*(b+k)≤_ at hi
 simp only[zero_mul,zero_add,one_mul];rw[Nat.mul_add] at hi;omega
def fibre (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k:ℕ):K[X]:=
 ((lineShiftHom x y (F.coeff k)).coeff 0).coeff 0
private theorem seedW {P:BiPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
  (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h P) (i j:ℕ):
  (((lineShiftHom x y P).coeff j).coeff i).natDegree≤ h:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro l hl
 by_contra hn
 have hh:=P64C6Weights.lineShift_weight P x y q h hp hy i j l hn
 simp only[zero_mul,zero_add,one_mul] at hh
 omega
theorem fibre_cap {F:ContactPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
  (hy:y.natDegree≤ q) (hf:mixed q F≤ h) (k:ℕ):(fibre F x y k).natDegree≤ h:=
 seedW x y hy (slice_weight hf k) 0 0
variable {w W s q T H:ℕ}
end
section
variable {w W s q T H:ℕ}
abbrev Box (d cap:ℕ):=(Σ p:Fin d,Fin (p.val+1)) × Fin (cap+1)
theorem box_card (d cap:ℕ):Fintype.card (Box d cap)=d*(d+1)/2*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 simp only[Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
  smul_eq_mul,mul_one]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>i),Finset.sum_range_id]
 cases d
 ·decide
 rename_i n
 rw[Nat.add_sub_cancel]
 have h:(n+1)*(n+1+1)=(n+1)*n+2*(n+1):=by ring
 omega
end
end
end
section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open B6407MixedGradedShear P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
end
section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
end
section
open B6407Prefix
end
section
end
section
open B6401KerDOrders B6407Prefix
theorem zero_site (x:K) (P:K[X]) (f:BiPoly K):
  ((shiftBi x (P.eval x) f).coeff 0).coeff 0=(f.eval P).eval x:=by
 let Q:=P.comp (C x+X)-C (P.eval x)
 have q:Q.eval 0=0:=by simp[Q,eval_comp]
 have r:=congrArg (fun p:K[X]=>p.eval 0) (sd_e x (P.eval x) P f)
 change ((shiftBi x _ f).eval Q).eval 0=_ at r
 have b (R:BiPoly K):(R.eval Q).eval 0=(R.map (evalRingHom 0)).eval (Q.eval 0):=
  (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) Q).symm
 rw[b,q,←coeff_zero_eq_eval_zero,
  coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
 exact r
open B6402HardFactor B6407NativeLabelAssembly B6407Table4Common
open B6407HybridP64 (linePow eval_linePow)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I→ F} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:F} {P:F[X]} {A:Finset I} (d:NativeAt g z P A)
private theorem slope47:d.D.F.natDegree≤1:=by
 rw[d.contact]
 exact natDegree_map_le.trans g.slope.le
private theorem shape47:d.D.F=C d.D.f0+C d.D.f1*X:=by
 apply Polynomial.ext
 intro j
 rcases j with _|⟨j⟩
 ·simp[KerD45Data.f0,KerD45Data.f1]
 rcases j with _|⟨j⟩
 ·simp[KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
 rw[coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
 simp[coeff_mul_X]
set_option maxHeartbeats 270000 in
include d in
theorem fit_unit (i:I) (hk:g.k i=0) (hit:i∈A):
  (fibre g.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0:=by
 let x:=BinaryIRSProfile.domain i
 have fit:d.D.P.eval x=d.D.y i:=(d.fullFits i).mp (d.fitSet.symm ▸ hit)
 have fity:(linePow u₀ u₁ q i).eval z=d.D.y i:=by rw[eval_linePow,d.received]
 unfold fibre
 rw[←sd_coeff,sd_F,←d.contact,fity]
 rw[←KerD45Data.f1]
 intro hn
 rw[←fit,zero_site] at hn
 have hv:=d.D.hFvan
 rw[←KerD45Data.F] at hv
 rw[shape47 d] at hv
 simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
 have fz:=congrArg (fun p:F[X]=>p.eval x) hv
 rw[eval_add,eval_mul,hn,zero_mul,add_zero,eval_zero] at fz
 apply d.exactOrder i
 rw[d.orders,hk]
 apply native_order_converse (k:=0) x (d.D.y i) d.D.f_coord d.D.f0 d.D.f1 (by simpa only [KerD45Data.F] using shape47 d)
 ·intro j k jk
  rw[show j=0 by omega,show k=0 by omega,←fit,zero_site]
  exact fz
 ·intro j k jk
  rw[show j=0 by omega,show k=0 by omega,←fit,zero_site]
  exact hn
end
end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
section
structure Graph (K:Type) [Field K] (q d:ℕ) where
 A:K[X]
 B:K[X]
 S:Finset K
 hq:q=1∨q=2
 hd:0< d
 ad:A.natDegree≤ d
 bd:B.natDegree≤ d
 da:A.derivative=0
 db:B.derivative=0
 rd: ∀z∈S,(A+C (z^q)*B).natDegree=d
 pr: ∀z∈S,IsCoprime (A+C (z^q)*B) B
 cp: ∀z∈S,∀y∈S,z≠y→IsCoprime (A+C (z^q)*B) (A+C (y^q)*B)
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
def r (z:K):=g.A+C (z^q)*g.B
theorem dr (z:K):(g.r z).derivative=0:=by
 rw[r,derivative_add,derivative_C_mul,g.da,g.db,mul_zero,add_zero]
theorem nz (z:K) (hz:z∈g.S):g.r z≠0:=by
 have hh:0<(g.r z).natDegree:=(g.rd z hz).symm ▸ g.hd
 exact fun e=> by simp[e] at hh
theorem poly_zero (P:K[X]) (pd:P.natDegree< g.S.card*d)
  (div:∀z∈g.S,g.r z∣P):P=0:=by
 by_contra pn
 have dvd:(∏z∈g.S,g.r z)∣P:=by
  apply Finset.prod_dvd_of_coprime _ div
  exact fun z hz y hy e=> g.cp z hz y hy e
 have cap:=natDegree_le_of_dvd dvd pn
 rw[natDegree_prod _ _ g.nz] at cap
 have size:=(Finset.sum_le_sum (s:=g.S)
  (f:=fun _=> d) (g:=fun z=> (g.r z).natDegree) (fun z hz=> (g.rd z hz).symm.le)).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul] at size
 exact pd.not_ge size
theorem linear_zero (P Q:K[X]) {e:ℕ} (size:d+2*e< g.S.card*d)
  (pd:P.natDegree≤ e) (qd:Q.natDegree≤ e) (q1:q=1→Q=0)
  (div:∀z∈g.S,g.r z∣P+C z*Q):P=0∧Q=0:=by
 have red (qq:Q=0):P=0∧Q=0:=by
  refine ⟨g.poly_zero _ (by omega) ?_,qq⟩
  exact fun z hz=> by simpa [qq] using div z hz
 rcases g.hq with h|h
 ·exact red (q1 h)
 let W:=g.B*P^2+g.A*Q^2
 have ident (z:K):W-g.r z*Q^2=g.B*(P+C z*Q)^2:=by
  unfold W r
  rw[show z^q=z^2 by rw[h],map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination -(g.B*(C z)^2*Q^2)*(CharTwo.two_eq_zero (R:=K[X]))
 have hy:W=0:=by
  apply g.poly_zero
  ·apply lt_of_le_of_lt _ size
   unfold W
   refine natDegree_add_le_of_degree_le ?_ ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    have:=g.bd
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    have:=g.ad
    omega
  intro z hz
  rw[←sub_add_cancel W (g.r z*Q^2),ident]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_pow (div z hz) (by decide:2≠0)) _) (dvd_mul_right _ _)
 have V:Q^2=0:=by
  apply g.poly_zero
  ·rw[natDegree_pow]
   omega
  intro z hz
  have H:=ident z
  rw[hy,zero_sub,CharTwo.neg_eq] at H
  have dv:g.r z^2∣g.r z *Q^2:=by
   rw[H]
   exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div z hz) 2) _
  rw[sq] at dv
  exact (mul_dvd_mul_iff_left (g.nz z hz)).mp dv
 exact red (eq_zero_of_pow_eq_zero V)
end Graph
end
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
section
theorem swap_coeff (P:K[X][X]) (i j:ℕ):
  ((Bivariate.swap P).coeff i).coeff j=(P.coeff j).coeff i:=by
 induction P using Polynomial.induction_on' with
 | add p r hp hr=> simp only[map_add,coeff_add,hp,hr]
 | monomial n p=>
  induction p using Polynomial.induction_on' with
  | add p r hp hr=> simp only[map_add,coeff_add,hp,hr]
  | monomial m a=>
   rw[Bivariate.swap_monomial_monomial]
   by_cases h:n=j<;>by_cases k:m=i<;>simp[coeff_monomial,h,k,eq_comm]
theorem swap_bd (P:K[X][X]) (D:ℕ) (H:∀i,(P.coeff i).natDegree≤ D):
  (Bivariate.swap P).natDegree≤ D:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro i hi
 ext j
 rw[swap_coeff,coeff_zero,coeff_eq_zero_of_natDegree_lt ((H j).trans_lt hi)]
theorem swap_eval (P:K[X][X]) (z:K):
  P.map (evalRingHom z)=(Bivariate.swap P).eval (C z):=by
 induction P using Polynomial.induction_on' with
 | add p r hp hr=> simp only[map_add,Polynomial.map_add,eval_add,hp,hr]
 | monomial n p=>
  induction p using Polynomial.induction_on' with
  | add p r hp hr=> simp only[map_add,Polynomial.map_add,eval_add,hp,hr]
  | monomial m a=>
   rw[Bivariate.swap_monomial_monomial]
   rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,eval_monomial,eval_monomial,
    ← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,map_mul,map_pow]
   ring
def tile (D j k:ℕ):K[X]:=
 (k.choose j:K[X])*g.A^(k-j)*g.B^(D-k)
def jet (D j u:ℕ):K[X][X] →ₗ[K] K[X] where
 toFun P:= ∑k∈Finset.range (D+1),(Bivariate.swap P).coeff (q*k+u)*g.tile D j k
 map_add' P Q:=by simp only[map_add,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c P:=by
  simp only[map_smul,Polynomial.coeff_smul,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]
theorem jet_degree (D j u m:ℕ) (P:K[X][X]) (hd:P.natDegree≤ m):
  (g.jet D j u P).natDegree≤ m+(D-j)*d:=by
 change (∑k∈Finset.range (D+1),(Bivariate.swap P).coeff (q*k+u)*g.tile D j k).natDegree≤_
 apply natDegree_sum_le_of_forall_le
 intro k hk
 replace hk:=Finset.mem_range.mp hk
 by_cases hj:k< j
 ·simp[tile,Nat.choose_eq_zero_of_lt hj]
 refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
 ·rw[natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw[swap_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),coeff_zero]
 unfold tile
 rw[show D-j=(k-j)+(D-k) by omega,add_mul]
 refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
 ·refine natDegree_mul_le.trans ?_
  rw[natDegree_natCast,natDegree_pow,zero_add]
  exact Nat.mul_le_mul_left _ g.ad
 ·rw[natDegree_pow]
  exact Nat.mul_le_mul_left _ g.bd
theorem jet_dvd (D j u:ℕ) (P:K[X][X]) (r:K[X])
  (hh:r.map C∣P):r∣g.jet D j u P:=by
 obtain ⟨Q,rfl⟩:=hh
 change r∣∑k∈Finset.range (D+1),(Bivariate.swap (r.map C*Q)).coeff (q*k+u)*g.tile D j k
 apply Finset.dvd_sum
 intro k hk
 rw[map_mul,Bivariate.swap_map_C,coeff_C_mul]
 exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
end
section
theorem range_blocks (n q:ℕ) (f:ℕ→ K[X]):
  ∑i∈Finset.range (q*n),f i =
   ∑k∈Finset.range n,∑u∈Finset.range q,f (q*k+u):=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]
theorem tile_expand (D k:ℕ) (hk:k≤ D) (z:K):
  ∑j∈Finset.range (D+1),g.tile D j k*g.r z^j=g.B^D*C z^(q*k):=by
 have sub:Finset.range (k+1) ⊆ Finset.range (D+1):=Finset.range_mono (by omega)
 rw[←Finset.sum_subset sub (fun j _ hj=> by
  simp only[Finset.mem_range,not_lt] at hj
  simp[tile,Nat.choose_eq_zero_of_lt (by omega:k< j)])]
 have H:g.r z+g.A=C z^q*g.B:=by
  unfold r
  rw[add_comm,←add_assoc,CharTwo.add_self_eq_zero,zero_add,map_pow]
 calc
  _=(g.r z+g.A)^k*g.B^(D-k):=by
   rw[add_pow,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro j _
   unfold tile
   ring
  _=_:=by
   rw[H,mul_pow,←pow_mul,mul_assoc,←pow_add,Nat.add_sub_of_le hk,mul_comm]
def layer (D j:ℕ) (P:K[X][X]) (z:K):=
 ∑u∈Finset.range q,g.jet D j u P*C z^u
theorem layer_expand (D:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D) (z:K):
  g.B^D*P.map (evalRingHom z) =
   ∑j∈Finset.range (D+1),g.layer D j P z *g.r z^j:=by
 have qp:0< q:=by rcases g.hq with h|h<;>omega
 have hd:(Bivariate.swap P).natDegree< q*(D+1):=by
  rw[Nat.mul_succ]
  exact (swap_bd P _ hP).trans_lt (by omega)
 rw[swap_eval,eval_eq_sum_range' hd,range_blocks]
 simp only[Finset.mul_sum,pow_add,layer,jet,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
 conv_rhs=>
  arg 2
  ext j
  rw[Finset.sum_comm]
 conv_rhs=> rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro k hk
 replace hk:=Finset.mem_range.mp hk
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro u _
 calc
  _=(Bivariate.swap P).coeff (q*k+u)*C z^u*
    (∑j∈Finset.range (D+1),g.tile D j k*g.r z^j):=by
   rw[g.tile_expand D k (by omega)]
   ring
  _=_:=by
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j _
   ring
end
section
theorem range_zero (E:ℕ→ K[X]) {m:ℕ} (size:d+2*m< g.S.card*d)
  (ed:∀u< q,(E u).natDegree≤ m)
  (div:∀z∈g.S,g.r z∣∑u∈Finset.range q,E u*C z^u):
  ∀u< q,E u=0:=by
 rcases g.hq with h|h
 ·have eq:E 0=0:=by
   apply g.poly_zero
   ·have:=ed 0 (by omega)
    omega
   intro z hz
   simpa only [h,Finset.sum_range_one,pow_zero,mul_one] using div z hz
  intro u hu
  rwa [show u=0 by omega]
 have e:=g.linear_zero (E 0) (E 1) size (ed 0 (by omega)) (ed 1 (by omega)) (by omega)
  (fun z hz=> by simpa only [h,Finset.sum_range_succ,Finset.sum_range_zero,
   zero_add,pow_zero,pow_one,mul_one,mul_comm (E 1)] using div z hz)
 intro u hu
 rcases (show u=0∨u=1 by omega) with rfl|rfl
 ·exact e.1
 ·exact e.2
theorem layer_head (D j:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
  (hd:j≤ D) (zero:∀k< j,∀u< q,g.jet D k u P=0) (z:K):
  ∃R:K[X],g.B^D*P.map (evalRingHom z) =
   g.r z^j*(g.layer D j P z)+g.r z^(j+1)*R:=by
 rw[g.layer_expand D P hP z]
 let a:=fun k:ℕ=> g.layer D k P z*g.r z^k
 have ss:Finset.range (j+1) ⊆ Finset.range (D+1):=Finset.range_mono (by omega)
 have dvd:g.r z^(j+1)∣ ∑k∈Finset.range (D+1)\Finset.range (j+1),a k:=by
  refine Finset.dvd_sum fun k hk=> ?_
  have h:=(Finset.mem_sdiff.mp hk).2
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt (fun e=> h (Finset.mem_range.mpr e)))) _
 obtain ⟨R,eq⟩:=dvd
 refine ⟨R,?_⟩
 change (∑k∈Finset.range (D+1),a k)=_
 rw[← Finset.sum_sdiff ss,eq,Finset.sum_range_succ]
 have h: ∑k∈Finset.range j,a k=0:=by
  refine Finset.sum_eq_zero fun k hk=> ?_
  have hh:g.layer D k P z=0:=by
   refine Finset.sum_eq_zero fun u hu=> ?_
   rw[zero k (Finset.mem_range.mp hk) u (Finset.mem_range.mp hu),zero_mul]
  exact mul_eq_zero_of_left hh _
 rw[h,zero_add,add_comm]
 unfold a
 rw[mul_comm (g.layer D j P z)]
theorem jet_zero (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
  (pm:P.natDegree≤ m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
  (div:∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z)):
  ∀u< q,g.jet D j u P=0:=by
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  refine g.range_zero (fun u=> g.jet D j u P) size ?_ ?_
  ·intro u _
   exact (g.jet_degree D j u m P pm).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
  intro z hz
  have H:=g.layer_head D j P hP hd (fun k hk=>
   ih k hk (by omega) (fun y hy=> (pow_dvd_pow _ (by omega:k+1≤ j+1)).trans (div y hy))) z
  obtain ⟨R,eq⟩:=H
  have dh:=dvd_mul_of_dvd_right (div z hz) (g.B^D)
  rw[eq] at dh
  have e:=(dvd_add_left (dvd_mul_right _ _)).mp dh
  rw[pow_succ] at e
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (g.nz z hz))).mp e
end
section
theorem jet_step (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
  (pm:P.natDegree≤ m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
  (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) (z:K):
  ∃R:K[X],g.B^D*P.map (evalRingHom z) =
   g.r z^j*(g.layer D j P z)+g.r z^(j+1)*R:=
 g.layer_head D j P hP hd (fun k hk=>
  g.jet_zero D k m P hP pm size (by omega)
   (fun y hy=> (pow_dvd_pow _ (by omega:k+1≤ j)).trans (div y hy))) z
theorem jet_flat (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
  (pm:P.natDegree≤ m) (a:K[X]) (size:d+2*(a.natDegree+(m+D*d))< g.S.card*d) (hd:j≤ D)
  (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z))
  (ddiv:∀z∈g.S,g.r z^(j+1)∣(a*P.map (evalRingHom z)).derivative):
  ∀u< q,(a*g.jet D j u P).derivative=0:=by
 refine g.range_zero (fun u=> (a*g.jet D j u P).derivative) size ?_ ?_
 ·intro u _
  refine (natDegree_derivative_le _).trans (Nat.sub_le _ _ |>.trans
   (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ?_)))
  exact (g.jet_degree D j u m P pm).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
 intro z hz
 obtain ⟨R,eq⟩:=g.jet_step D j m P hP pm (by omega) hd div z
 have H:g.B^D*(a*P.map (evalRingHom z)) =
   g.r z^j*(a*g.layer D j P z)+g.r z^(j+1)*(a*R):=by
  linear_combination a*eq
 apply_fun derivative at H
 rw[derivative_mul,derivative_pow,g.db,mul_zero,zero_mul,zero_add,derivative_add,
  derivative_mul (f:=g.r z^j),derivative_pow,g.dr,mul_zero,zero_mul,zero_add,
  derivative_mul (f:=g.r z^(j+1)),derivative_pow,g.dr,mul_zero,zero_mul,zero_add] at H
 have dh:=dvd_mul_of_dvd_right (ddiv z hz) (g.B^D)
 rw[H] at dh
 have e:=(dvd_add_left (dvd_mul_right _ _)).mp dh
 rw[pow_succ] at e
 have e':=(mul_dvd_mul_iff_left (pow_ne_zero _ (g.nz z hz))).mp e
 have h:(a*g.layer D j P z).derivative =
   ∑u∈Finset.range q,(a*g.jet D j u P).derivative*C z^u:=by
  rw[layer,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw[←mul_assoc,derivative_mul,←map_pow,derivative_C,mul_zero,add_zero]
 rwa [h] at e'
theorem jet_lift (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
  (pm:P.natDegree≤ m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
  (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) (zero:∀u< q,g.jet D j u P=0):
  ∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z):=by
 intro z hz
 obtain ⟨R,eq⟩:=g.jet_step D j m P hP pm size hd div z
 have e:g.layer D j P z=0:=by
  refine Finset.sum_eq_zero fun u hu=> ?_
  rw[zero u (Finset.mem_range.mp hu),zero_mul]
 rw[e,mul_zero,zero_add] at eq
 have cp:IsCoprime (g.r z^(j+1)) (g.B^D):=(g.pr z hz).pow_left.pow_right
 exact cp.dvd_of_dvd_mul_left ⟨R,eq⟩
end
end Graph
section
theorem clip_zero (a L P:K[X]) (flat:(a*P).derivative=0)
  (div:L∣P) (E:Finset K) (pr:∀x∈E,(a*L).eval x≠0)
  (size:P.natDegree< L.natDegree+2*E.card) (zero:∀x∈E,P.eval x=0):
  P=0:=by
 obtain ⟨Q,rfl⟩:=div
 by_contra pn
 have ln:=left_ne_zero_of_mul pn
 have qn:=right_ne_zero_of_mul pn
 rw[natDegree_mul ln qn] at size
 have dvd (x:K) (hx:x∈E):(X-C x)^2∣Q:=by
  have ap:=pr x hx
  have lp:=right_ne_zero_of_mul (show a.eval x*L.eval x≠0 by rwa [←eval_mul])
  have qz:X-C x∣Q:=by
   apply dvd_iff_isRoot.mpr
   exact (mul_eq_zero.mp (show L.eval x*Q.eval x=0 by rw[←eval_mul,zero x hx])).resolve_left lp
  obtain ⟨R,rfl⟩:=qz
  rw[sq]
  apply mul_dvd_mul (dvd_refl _)
  apply dvd_iff_isRoot.mpr
  rw[←mul_assoc,derivative_mul,derivative_mul (f:=X-C x),derivative_sub,derivative_X,derivative_C] at flat
  have h:=congrArg (eval x) flat
  simp only[eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,zero_mul,zero_add,eval_zero,
   eval_one,sub_zero,one_mul,add_zero] at h
  rw[eval_mul] at ap
  exact (mul_eq_zero.mp h).resolve_left ap
 have dvs:(∏x∈E,(X-C x)^2)∣Q:=by
  refine Finset.prod_dvd_of_coprime ?_ dvd
  intro x _ y _ h
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow
 have cap:=natDegree_le_of_dvd dvs qn
 rw[Finset.prod_pow,natDegree_pow,natDegree_prod _ _ (fun x _=> X_sub_C_ne_zero x)] at cap
 simp only[natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at cap
 omega
theorem clip_tests [Fintype K] (a L:K[X]) (nz:a*L≠0) (n:ℕ)
  (room:(a*L).natDegree+n≤ Fintype.card K):
  ∃T:K[X] →ₗ[K] (Fin n→ K), ∀P:K[X],(a*P).derivative=0→L∣P →
   P.natDegree< L.natDegree+2*n→T P=0→P=0:=by
 let S:=(a*L).roots.toFinset
 have size:S.card≤(a*L).natDegree:=
  (Multiset.toFinset_card_le _).trans (card_roots' _)
 have size':n≤(Finset.univ\S).card:=by
  have e:=Finset.card_le_card_sdiff_add_card (s:=Finset.univ) (t:=S)
  rw[Finset.card_univ] at e
  omega
 obtain ⟨E,ss,ec⟩:=Finset.exists_subset_card_eq size'
 have pr: ∀x∈E,(a*L).eval x≠0:=
  fun x hx e=> (Finset.mem_sdiff.mp (ss hx)).2
   (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr e))
 let J:=Finset.equivFinOfCardEq ec
 refine ⟨LinearMap.pi (fun i:Fin n=> (aeval (J.symm i).val).toLinearMap),?_⟩
 intro P flat div pd eq
 apply clip_zero a L P flat div E pr (by rwa [ec])
 intro x hx
 have h:=congrFun eq (J ⟨x,hx⟩)
 change aeval (J.symm (J ⟨x,hx⟩)).val P=0 at h
 rw[J.symm_apply_apply,coe_aeval_eq_eval] at h
 exact h
end
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem jet_via_shift (D j m:ℕ) (P Q:K[X][X]) (L:K[X])
  (hP:∀i,(P.coeff i).natDegree≤ q*D) (hQ:∀i,(Q.coeff i).natDegree≤ q*D)
  (pm:P.natDegree≤ m) (qm:Q.natDegree≤ m)
  (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
  (div:∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z)-Q.map (evalRingHom z))
  (clip:L.map C∣Q):
  ∀u< q,L∣g.jet D j u P:=by
 intro u hu
 have E:=g.jet_zero D j m (P-Q) (fun i=> by
  rw[coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i)))
  ((natDegree_sub_le _ _).trans (max_le pm qm)) size hd
  (fun z hz=> by rw[Polynomial.map_sub];exact div z hz) u hu
 rw[map_sub,sub_eq_zero] at E
 rw[E]
 exact g.jet_dvd D j u Q L clip
theorem horizontal [Fintype K] (D j m n:ℕ) (a L:K[X])
  (nz:a*L≠0) (room:(a*L).natDegree+n≤ Fintype.card K)
  (size:d+2*(a.natDegree+(m+D*d))< g.S.card*d) (hd:j≤ D)
  (capacity:m+(D-j)*d< L.natDegree+2*n):
  ∃T:K[X][X] →ₗ[K] (Fin q×Fin n→ K), ∀P:K[X][X],
   (∀i,(P.coeff i).natDegree≤ q*D)→P.natDegree≤ m →
   (∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) →
   (∀z∈g.S,g.r z^(j+1)∣(a*P.map (evalRingHom z)).derivative) →
   (∀u< q,L∣g.jet D j u P) →
   T P=0 → ∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z):=by
 obtain ⟨W,test⟩:=clip_tests a L nz n room
 refine ⟨LinearMap.pi (fun i:Fin q×Fin n=>
  (LinearMap.proj i.2).comp (W.comp (g.jet D j i.1))),?_⟩
 intro P hP pm div ddiv clip zero
 have flat:=g.jet_flat D j m P hP pm a size hd div ddiv
 refine g.jet_lift D j m P hP pm (by omega) hd div ?_
 intro u hu
 refine test _ (flat u hu) (clip u hu)
  ((g.jet_degree D j u m P pm).trans_lt capacity) ?_
 ext i
 exact congrFun zero (⟨u,hu⟩,i)
