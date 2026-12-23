import ProximityPrize.SubmissionBinaryLower.PackOfFourthGram47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)
def dot (Q:Finset J) (f:I→ J→ℝ) (s t:I):ℝ:= ∑k∈Q,f s k*f t k
def Pos (S:Finset I) (G:I→ I→ℝ):Prop:=
 ∀w:I→ℝ,0≤∑i∈S,∑j∈S,w i*w j*G i j
theorem form (w:I→ℝ):
  (∑i∈S,∑j∈S,w i*w j*dot Q f i j) =
  ∑a∈Q,(∑i∈S,w i*f i a)^2:=by
 calc
  _ = ∑p∈S×ˢS,∑a∈Q,(w p.1*f p.1 a)*(w p.2*f p.2 a):=by
   rw[Finset.sum_product]
   refine Finset.sum_congr rfl fun i _=> Finset.sum_congr rfl fun j _=>?_
   unfold dot
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun a _=>?_
   ring
  _=_:=by
   rw[Finset.sum_comm]
   refine Finset.sum_congr rfl fun a _=>?_
   rw[Finset.sum_product,pow_two,Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=>?_
   rw[Finset.mul_sum]
theorem dot_pos:Pos S (dot Q f):=by
 intro w
 rw[form]
 exact Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem Pos.times {G:I→ I→ℝ} (h:Pos S G):
  Pos S (fun i j=>G i j*dot Q f i j):=by
 intro w
 suffices hh:(∑i∈S,∑j∈S,w i*w j*(G i j*dot Q f i j))=
   ∑a∈Q,∑i∈S,∑j∈S,(w i*f i a)*(w j*f j a)*G i j by
  rw[hh]
  exact Finset.sum_nonneg fun a _=>h (fun i=>w i*f i a)
 rw[Finset.sum_comm (s:=Q)]
 refine Finset.sum_congr rfl fun i _=>?_
 rw[Finset.sum_comm (s:=Q)]
 refine Finset.sum_congr rfl fun j _=>?_
 unfold dot
 rw[Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun a _=>?_
 ring
theorem cube_form (w:I→ℝ):
  (∑i∈S,∑j∈S,w i*w j*dot Q f i j^3) =
  ∑a∈Q,∑b∈Q,∑c∈Q,(∑i∈S,w i*(f i a*f i b*f i c))^2:=by
 let h (i:I) (p:J×J×J):=f i p.1*f i p.2.1*f i p.2.2
 have eq (i j:I):dot Q f i j^3=dot (Q×ˢ(Q×ˢQ)) h i j:=by
  rw[pow_succ',pow_two]
  unfold dot
  rw[Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _=>?_
  rw[Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  rw[Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _=>?_
  simp only[h]
  ring
 simp_rw[eq]
 rw[form]
 simp only[Finset.sum_product,h]
end
end Quintic47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
section
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace Quintic47
noncomputable section
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)
def fee (b c:J) (x:ℝ):ℝ:=x^2+2*(if b=c then 0 else x^2)
theorem fee_nonneg (b c:J) (x:ℝ):0≤ fee b c x:=by
 unfold fee
 split_ifs<;>positivity
theorem row (b:J) (z:J→ℝ) (T:Finset J) (count:T.card≤2097152):
  3*(∑c∈T,z c)^2≤2097154*∑c∈T,fee b c (z c):=by
 let ys:=∑c∈T,z c
 have eq (c:J):
   6*2097154*ys*z c≤2097154^2*fee b c (z c)+3*ys^2+
   (if b=c then 6*ys^2 else 0):=by
  unfold fee
  split_ifs
  ·linarith only[sq_nonneg (2097154*z c-3*ys)]
  ·linarith only[sq_nonneg (2097154*z c-ys)]
 have sum:=Finset.sum_le_sum (s:=T) fun c _=> eq c
 simp only[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  Finset.sum_ite_eq] at sum
 have ct:(T.card:ℝ)≤2097152:=by exact_mod_cast count
 have extra:(if b∈T then 6*ys^2 else 0)≤6*ys^2:=by split_ifs<;>first | exact le_rfl | positivity
 unfold ys at *
 linarith only[sum,extra,mul_le_mul_of_nonneg_right ct (sq_nonneg (∑c∈T,z c))]
theorem triples (F:J→ J→ J→ℝ) (ab:∀b c d,F b c d=F c b d)
  (ac:∀b c d,F b c d=F d c b):
  (∑b∈Q,∑c∈Q,fee b c (F b c c)) ≤ ∑b∈Q,∑c∈Q,∑d∈Q,F b c d^2:=by
 let zs (b c:J):=if b=c then 0 else F b c c^2
 have eq (b c:J) (hb:b∈Q) (hc:c∈Q):
   zs b c+zs c b+(if b=c then ∑d∈Q,F d b b^2 else 0) ≤ ∑d∈Q,F b c d^2:=by
  by_cases h:b=c
  ·subst c
   simp only[zs,if_true,zero_add]
   exact le_of_eq (Finset.sum_congr rfl fun d _=>by rw[ac])
  ·have h':c≠b:=Ne.symm h
   have hh:=Finset.sum_le_sum (s:=Q) (f:=fun d=> (if c=d then F b c c^2 else 0)+
    (if b=d then F c b b^2 else 0)) (g:=fun d=> F b c d^2) (by
     intro d hd
     by_cases h1:c=d
     ·subst d
      simp[h]
     by_cases h2:b=d
     ·subst d
      simp only[if_neg h',if_true,zero_add]
      rw[ab c b b]
     simp only[if_neg h1,if_neg h2,zero_add]
     exact sq_nonneg _)
   simpa only [zs,if_neg h,if_neg h',add_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,
    if_pos hb,if_pos hc] using hh
 have hh (b:J) (hb:b∈Q):
   (∑c∈Q,zs b c)+(∑c∈Q,zs c b)+(∑d∈Q,F d b b^2) ≤ ∑c∈Q,∑d∈Q,F b c d^2:=by
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hb] using
   Finset.sum_le_sum (s:=Q) (eq b · hb ·)
 have both:=Finset.sum_le_sum hh
 simp only[Finset.sum_add_distrib] at both
 rw[Finset.sum_comm (f:=fun b c=>zs c b),Finset.sum_comm (f:=fun b d=>F d b b^2)] at both
 simp only[fee,Finset.sum_add_distrib,←Finset.mul_sum]
 unfold zs at both
 linarith only[both]
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)
theorem spread (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  Pos S (fun i j=>2097154*dot Q f i j^3-3*D^2*dot Q f i j):=by
 intro w
 simp only[mul_sub,mul_left_comm (w _ *w _) (2097154:ℝ),mul_left_comm (w _ *w _) (3*D^2),
  Finset.sum_sub_distrib,←Finset.mul_sum,cube_form,form]
 let F (b c d:J):= ∑i∈S,w i*(f i b*f i c*f i d)
 have ab (b c d:J):F b c d=F c b d:=Finset.sum_congr rfl fun i _=> by ring
 have ac (b c d:J):F b c d=F d c b:=Finset.sum_congr rfl fun i _=> by ring
 have tt (b:J): ∑c∈T,F b c c=D*(∑i∈S,w i*f i b):=by
  unfold F
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw[←diag i hi]
  unfold dot
  rw[Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _=>by ring
 have row_bound (b:J):3*D^2*(∑i∈S,w i*f i b)^2≤2097154*∑c∈Q,fee b c (F b c c):=by
  rw[mul_assoc,←mul_pow,←tt]
  apply (row b (fun c=>F b c c) T count).trans
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>fee_nonneg _ _ _) (by norm_num)
 have both:=Finset.sum_le_sum (s:=Q) fun b _=>row_bound b
 simp only[←Finset.mul_sum] at both
 exact sub_nonneg.mpr (both.trans (mul_le_mul_of_nonneg_left (triples Q F ab ac) (by norm_num)))
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
def Tier (s:ℤ) (B:ℕ):Prop:=
 (s=516∧1600000000000000000≤ B) ∨
 (s=510∧489000000000000000≤ B) ∨
 (s=501∧274000000000000000≤ B) ∨
 (s=486∧164000000000000000≤ B) ∨
 (s=452∧93000000000000000≤ B) ∨
 (s=397∧66000000000000000≤ B)
theorem high (f:I→ J→ℤ)
  (top:∀i∈S,Sphere47.gram Q f i i≤7250000000000000)
  (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q f i j≤-1000000000000):
  S.card≤7251:=by
 let G:=Sphere47.gram Q f
 have pos:0≤∑i∈S,∑j∈S,G i j:=by
  calc
   _ ≤ ∑k∈Q,(∑i∈S,f i k)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
   _=_:=by
    unfold G Sphere47.gram
    simp_rw[pow_two,Finset.sum_mul,Finset.mul_sum]
    rw[Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm
 have ub (i:I) (hi:i∈S):
   (∑j∈S,G i j)≤7251000000000000-(S.card:ℤ)*1000000000000:=by
  calc
   _ ≤ ∑j∈S,((if i=j then 7251000000000000 else 0)-1000000000000:ℤ):=by
    refine Finset.sum_le_sum fun j hj=>?_
    split_ifs with h
    ·subst j
     exact top i hi
    ·exact pair i hi j hj h
   _=_:=by simp[Finset.sum_sub_distrib,hi]
 have h:=pos.trans (Finset.sum_le_sum ub)
 rw[Finset.sum_const,nsmul_eq_mul] at h
 by_contra fail
 exact not_lt.mpr h (mul_neg_of_pos_of_neg (by omega) (by omega))
end
end
end Quintic47
end
section
variable {L:Type*} [Field L] [CharP L 2]
namespace Sphere47
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℤ)
def phi (x:ℤ):=x^3+6750000000000*x^2-4*2250000000000^3
theorem phi_eq (x:ℤ):phi x=(x-2250000000000)*(x+4500000000000)^2:=by
 unfold phi
 ring
end Sphere47
end
section
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace Sphere47
abbrev Coord (L:Type*):=Σ _:Option L,List L
variable (s:Finset (Option L)) (d:Option L→ Deck L)
noncomputable def active:Finset (Coord L):=s.sigma fun k=>(d k).keys
end Sphere47
namespace Cubic49
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
end
end Cubic49
namespace Sphere47
variable (s:Finset (Option L)) (d:Option L→ Deck L)
end Sphere47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
noncomputable def flag (p:Prop):=if p then (1:ℕ) else 0
noncomputable def exceptional (D:KerD45Data) (i:I):=flag (D.k i=2∧a D i=0)
noncomputable def one (D:KerD45Data) (i:I):=flag (D.k i=1)
noncomputable def zero (D:KerD45Data) (i:I):=flag (D.k i=0)
noncomputable def three (D:KerD45Data) (i:I):=flag (3≤ D.k i)
noncomputable def hit (D:KerD45Data) (P:L[X]) (i:I):=flag (P.eval (x i)=y D i)
noncomputable def regular (D:KerD45Data):=Finset.univ.filter fun i=>D.k i=2
noncomputable abbrev resultant47 (D:KerD45Data):=resultant (f D) (h D) 5 4
def Member (D:KerD45Data) (P:L[X]):Prop :=
 P.natDegree≤1048575∧(h D).eval P≠0∧(f D).eval P=(h D).eval P*P.derivative
structure Cell (D:KerD45Data) (i:I) (d:Deck L) (c:ℕ):Prop where
 spend:d.cost+3050000000*zero D i+1420000000*one D i ≤
  10000^2*rootMultiplicity (x i) (resultant47 D)+3870250000+3229750000*three D i+
   200000*c
 mark:i∈regular D → [y D i]∈d.keys∧d.wt [y D i]=70500
 earn:∀ P:L[X],Member D P → rootMultiplicity (x i) ((h D).eval P)≤H D →
  10000*rootMultiplicity (x i) ((h D).eval P)+40500*hit D P i+9500*three D i+c ≤
   d.reward (taylor (x i) P) ∧
  d.count (taylor (x i) P)+2*hit D P i ≤
   rootMultiplicity (x i) ((h D).eval P)+4*(zero D i+one D i)
end
section
noncomputable abbrev err (D:KerD45Data) := ∑i,exceptional D i
def Prices51 (D:KerD45Data):Prop:=
 ((∃s:KerD45Syzygy D,B6407NativePlace.GInput47 s) ∨
  2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1)) ∧
 1000*(H D+4*(D.n0+D.n1))+500*D.n0≤4503140000+2690*(D.n0+D.n1+D.n3)
structure Area (D:KerD45Data):Prop where
 low:D.n0+D.n1≤55312
 high:D.n3≤23352
 exc:D.n0+D.n1+D.n3≤55312
 cap:H D≤4530590
 ok:Prices51 D
 dense:H D+6*(D.n0+D.n1)≤4770000
theorem flag_sum (p:I→ Prop) [DecidablePred p]:(∑i,flag (p i))=(Finset.univ.filter p).card:=by
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sums0 (D:KerD45Data):(∑i,zero D i)=D.n0:=by
 unfold KerD45Data.n0 zero
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sums1 (D:KerD45Data):(∑i,one D i)=D.n1:=by
 unfold KerD45Data.n1 one
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sums3 (D:KerD45Data):(∑i,three D i)=D.n3:=by
 unfold KerD45Data.n3 three
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sumsR (D:KerD45Data) :
  (regular D).card+D.n0+D.n1+D.n3=2097152:=by
 rw[←sums0,←sums1,←sums3,regular,←flag_sum]
 simp only[←Finset.sum_add_distrib]
 calc
  _ = ∑_i:I,(1:ℕ):=by
   apply Finset.sum_congr rfl
   intro i _
   unfold zero one three flag
   split_ifs<;>omega
  _=_:=by simp[BinaryIRSProfile.card_index]
end
section
noncomputable def stamp (i:I):=some (x i)
theorem x_inj:Function.Injective x:=ι.injective.comp BinaryIRSProfile.domain.injective
theorem stamp_inj:Function.Injective stamp:=fun _ _ h=>x_inj (Option.some.inj h)
end
section
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
section
open B6401QuotInterp B6402HardFactor B6407NativeLabelAssembly
open B6401Params (wY)
namespace N47
variable {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A)
theorem slope47:d.D.F.natDegree≤1:=by
 rw[d.contact]
 exact natDegree_map_le.trans g.slope.le
theorem shape47:d.D.F=C d.D.f0+C d.D.f1*X:=by
 apply Polynomial.ext
 intro j
 rcases j with _|⟨j⟩
 ·simp[KerD45Data.f0,KerD45Data.f1]
 rcases j with _|⟨j⟩
 ·simp[KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
 rw[coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
 simp[coeff_mul_X]
theorem mapped47 (k j:ℕ):
  (((g.F.coeff k).coeff j).map (spec47 z)) =
   ((d.D.F.coeff k).coeff j).map ι:=by
 rw[d.contact]
 simp only[evalZContact,coeff_map,coe_mapRingHom,Polynomial.map_map]
 rfl
theorem allPrim47 (clean:Clean g z) (v:L):
  residue (shiftBi v 0 (f d.D))≠0∨residue (shiftBi v 0 (h d.D))≠0:=by
 by_contra! e
 have zero (r:BiPoly K) (hr:residue (shiftBi v 0 (r.map (mapRingHom ι)))=0)
   (j:ℕ):((r.coeff j).map ι).eval v=0:=by
  rw[shifted_fibre] at hr
  have hr':(r.map (mapRingHom ι)).map (evalRingHom v)=0:=by simpa using hr
  have ce:((r.map (mapRingHom ι)).map (evalRingHom v)).coeff j=(0:L[X]).coeff j:=
   congrArg (fun t:L[X]=> t.coeff j) hr'
  rw[coeff_map,coeff_map,coeff_zero] at ce
  exact ce
 apply clean.1 v
 intro k j
 rw[mapped47 d]
 rcases k with _|⟨k⟩
 ·simpa only [KerD45Data.f0] using zero _ e.1 j
 rcases k with _|⟨k⟩
 ·simpa only [KerD45Data.f1] using zero _ e.2 j
 rw[coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
 simp
theorem primitive47 {D:KerD45Data}
  (prim:∀v:L,residue (shiftBi v 0 (f D))≠0∨residue (shiftBi v 0 (h D))≠0)
  (i:I) (hv:residue (sh D i)=0):residue (sf D i)≠0:=by
 intro fv
 have both:=prim (x i)
 unfold sf at fv
 unfold sh at hv
 rw[shifted_fibre] at fv hv
 rw[shifted_fibre,shifted_fibre] at both
 have ze:=(taylorEquiv (y D i)).injective (by simpa using fv)
 have zh:=(taylorEquiv (y D i)).injective (by simpa using hv)
 exact both.elim (fun v=> v (by simp[ze])) (fun v=> v (by simp[zh]))
theorem capped47 (clean:Clean g z):
  WeightedCap 1048575 d.D.W_F (f d.D)∧WeightedCap 1048575 (H d.D) (h d.D) ∧
  (residue (infinityChart 1048575 d.D.W_F (f d.D))≠0∨residue (infinityChart 1048575 (H d.D) (h d.D))≠0):=by
 have eq:wdeg wY d.D.F=d.D.W_F:=by rw[d.contact,d.weight];exact clean.2
 have lo:5242874≤ d.D.W_F:=by
  have:=d.D.hWF_lo
  unfold wY at this
  omega
 have bound (k j:ℕ) (nz:(d.D.F.coeff k).coeff j≠0):
   ((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574≤ d.D.W_F:=
  (wdeg_le_iff _ _ _).mp eq.le k j _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz)
 have fCap:WeightedCap 1048575 d.D.W_F (f d.D):=by
  intro j n
  unfold f KerD45Data.f0 at n ⊢
  rw[coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
  rw[coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
  simpa only [zero_mul,add_zero] using bound 0 j n
 have hCap:WeightedCap 1048575 (H d.D) (h d.D):=by
  intro j n
  unfold h KerD45Data.f1 at n ⊢
  rw[coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
  rw[coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
  exact Nat.le_sub_of_add_le (by simpa only [one_mul] using bound 1 j n)
 refine ⟨fCap,hCap,?_⟩
 have top: ∃k j i:ℕ,((d.D.F.coeff k).coeff j).coeff i≠0∧i+j*wY+k*(wY-1)=d.D.W_F:=by
  by_contra! no
  have d':wdeg wY d.D.F≤ d.D.W_F-1:=by
   apply (wdeg_le_iff _ _ _).mpr
   intro k j i n
   have:=(wdeg_le_iff _ _ _).mp eq.le k j i n
   have:=no k j i n
   omega
  rw[eq] at d'
  omega
 obtain ⟨k,j,i,n,e⟩:=top
 have kk:k≤1:=(le_natDegree_of_ne_zero (p:=d.D.F) (n:=k)
  (fun z=> n (by rw[z,coeff_zero,coeff_zero]))).trans (slope47 d)
 have nz:(d.D.F.coeff k).coeff j≠0:=fun p=> n (by rw[p,coeff_zero])
 have lower:=le_natDegree_of_ne_zero n
 have upper:=bound k j nz
 unfold wY at e
 have exact':((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574=d.D.W_F:=by omega
 rcases Nat.eq_zero_or_pos k with kz|kp
 ·subst k
  left
  apply infinity_cap_primitive
  refine ⟨j,?_,?_⟩
  ·simpa only [f,KerD45Data.f0,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
  ·simpa only [f,KerD45Data.f0,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,zero_mul,add_zero] using exact'
 ·have ko:k=1:=by omega
  subst k
  right
  apply infinity_cap_primitive
  refine ⟨j,?_,?_⟩
  ·simpa only [h,KerD45Data.f1,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
  ·simp only[h,KerD45Data.f1,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,H]
   omega
theorem sizeMap47 (D:KerD45Data):
  (f D).natDegree≤5∧(h D).natDegree=4∧resultant (f D) (h D) 5 4≠0 ∧
  (resultant (f D) (h D) 5 4).natDegree≤ R D:=by
 have inj:Function.Injective (mapRingHom ι):=Polynomial.map_injective ι ι.injective
 unfold f h
 rw[resultant_map_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective inj,
  natDegree_map_eq_of_injective inj]
 refine ⟨D.f0_natDegree_le,D.f1_natDegree_eq,D.ResY_ne_zero,?_⟩
 apply D.natDegree_ResY_le.trans
 have l:=D.hWF_lo
 unfold R H
 unfold wY at *
 omega
end N47
end
namespace N47
variable (D:KerD45Data) (i:I)
theorem shiftDerivative47 (v w:K) (j:ℕ):
  (shiftBi v w D.f0).coeff (2*j+1)=((shiftBi v w D.f1).coeff (2*j)).derivative ∧
  ((shiftBi v w D.f0).coeff (2*j)).derivative=0:=by
 rw[D.shiftBi_f0_eq,D.shiftBi_f1_eq,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff,
  derivative_sum,derivative_sum]
 constructor
 ·apply Finset.sum_congr rfl
  intro k _
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    if_neg (by omega:2*j+1≠2*k.val),zero_add]
  by_cases eq:j=k.val
  ·simp[eq,derivative_add,derivative_mul,derivative_comp_X_sq_char2]
  ·rw[if_neg (by omega),if_neg (by omega)]
   simp
 ·apply Finset.sum_eq_zero
  intro k _
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega:2*j≠2*k.val+1),add_zero]
  split<;>simp[derivative_comp_X_sq_char2]
theorem sfMap:sf D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).map (mapRingHom ι):=
 (map_shiftBi _ _ _ _).symm
theorem shMap:sh D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).map (mapRingHom ι):=
 (map_shiftBi _ _ _ _).symm
theorem hParity47 (j:ℕ) (odd:j%2=1):(sh D i).coeff j=0:=by
 rw[shMap,coeff_map,native_shift_slope_parity D i j odd,map_zero]
theorem fParity47 (a b:ℕ) (oa:a%2=1) (ob:b%2=1):
  ((sf D i).coeff b).coeff a=0:=by
 rw[sfMap,coeff_map,coe_mapRingHom,coeff_map,native_shift_constant_parity D i a b oa ob,map_zero]
theorem fDerivative47 (j:ℕ):(sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative ∧
  ((sf D i).coeff (2*j)).derivative=0:=by
 have t:=shiftDerivative47 D (BinaryIRSProfile.domain i) (D.y i) j
 rw[sfMap,shMap]
 simp only[coeff_map,coe_mapRingHom,derivative_map,t.1,t.2,Polynomial.map_zero,and_self]
theorem ordLift47 (p:BiPoly K) (m:ℕ):
  OrdinaryOrder (p.map (mapRingHom ι)) m↔OrdinaryOrder p m:=by
 simp only[OrdinaryOrder,coeff_map,coe_mapRingHom,map_eq_zero_iff ι ι.injective]
theorem correctedMap47 (p q:BiPoly K):
  corrected (p.map (mapRingHom ι)) (q.map (mapRingHom ι))=
   (corrected p q).map (mapRingHom ι):=by
 simp[corrected]
theorem resMap47 (p:BiPoly K):
  residue (p.map (mapRingHom ι))=(residue p).map ι:=by
 unfold residue
 rw[Polynomial.map_map,Polynomial.map_map]
 congr 1
 apply RingHom.ext
 intro t
 change (t.map ι).eval 0=ι (t.eval 0)
 rw[←Polynomial.eval_map_apply,map_zero]
theorem thirdBase47 (D:KerD45Data) (i:I) (three:D.k i=3)
  (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let sf:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
  let sh:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
  residue sh=0∧(sf.coeff 5).coeff 0≠0 ∧
   residue sf=C ((sf.coeff 5).coeff 0)*X^5:=by
 intro sf sh
 have raw:=D.local_biMult_f0_f1 i
 have h1 (a b:ℕ) (ab:a+b<5):(sh.coeff b).coeff a=0:=
  raw.2 a b (by rw[three];exact ab)
 have f0 (a b:ℕ) (ab:a+b<5):(sf.coeff b).coeff a=0:=
  raw.1 a b (by rw[three];exact ab)
 have hcap:sh.natDegree≤4:=(shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
 have fcap:sf.natDegree≤5:=(shift_degree _ _ _).le.trans D.f0_natDegree_le
 have zero:residue sh=0:=by
  apply Polynomial.ext
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sh.coeff j).eval 0=0
  by_cases jsmall:j<5
  ·rw[←coeff_zero_eq_eval_zero,h1 0 j (by omega)]
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have fs:residue sf≠0:=by
  intro e
  have h:=zero
  unfold sf at e
  unfold sh at h
  rw[shifted_fibre] at e h
  have ze:=(taylorEquiv (D.y i)).injective (by simpa using e)
  have zh:=(taylorEquiv (D.y i)).injective (by simpa using h)
  exact both.elim (fun v=> v ze) (fun v=> v zh)
 have sz:(sf.coeff 5).coeff 0≠0:=by
  intro s0
  apply fs
  apply Polynomial.ext
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sf.coeff j).eval 0=0
  by_cases h5:j=5
  ·rwa [h5,←coeff_zero_eq_eval_zero]
  by_cases under:j<5
  ·rw[←coeff_zero_eq_eval_zero,f0 0 j (by omega)]
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 refine ⟨zero,sz,?_⟩
 apply Polynomial.ext
 intro j
 rw[residue,coeff_map,coeff_C_mul_X_pow]
 change (sf.coeff j).eval 0=_
 rw[←coeff_zero_eq_eval_zero]
 split_ifs with eq
 ·rw[eq]
 ·by_cases under:j<5
  ·exact f0 0 j (by omega)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:sf.natDegree< j),coeff_zero]
theorem thirds47 (three:D.k i=3)
  (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  (OrdinaryOrder (sh D i) 5∧¬OrdinaryOrder (sh D i) 6 ∧
   OrdinaryOrder (corrected (sf D i) (sh D i)) 7) ∧
  ∀P:L[X],(f D).eval P=(h D).eval P*P.derivative →
   P.eval (x i)=y D i:=by
 obtain ⟨zero,sz,mono⟩:=thirdBase47 D i three both
 constructor
 ·rw[sfMap,shMap,correctedMap47,ordLift47,ordLift47,ordLift47]
  exact native_third_orders D i three sz
 intro P gp
 let r:=taylor (x i) P-C (y D i)
 have he:(residue (sh D i)).eval (r.eval 0)=((h D).eval P).eval (x i):=by
  rw[←eval_residue]
  unfold sh r
  rw[shifted_eval,taylor_eval,zero_add]
 have fe:(residue (sf D i)).eval (r.eval 0)=((f D).eval P).eval (x i):=by
  rw[←eval_residue]
  unfold sf r
  rw[shifted_eval,taylor_eval,zero_add]
 rw[shMap,resMap47,zero,Polynomial.map_zero,eval_zero] at he
 rw[sfMap,resMap47,mono,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,gp,eval_mul,←he,zero_mul] at fe
 have v:=(mul_eq_zero.mp fe).resolve_left ((map_ne_zero_iff ι ι.injective).mpr sz)
 apply sub_eq_zero.mp
 have vr:r.eval 0=0:=by by_contra hn;exact pow_ne_zero 5 hn v
 simpa [r,taylor_eval] using vr
end N47
section
open B6401QuotInterp B6402HardFactor B6407NativeLabelAssembly
namespace N47
variable {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A) (i:I)
theorem lowEnds47:
  ¬OrdinaryOrder (sf d.D i) (2*d.D.k i+1)∨¬OrdinaryOrder (sh d.D i) (2*d.D.k i+1):=by
 rw[sfMap,shMap,ordLift47,ordLift47]
 by_contra! h
 apply d.exactOrder i
 exact native_order_converse _ _ d.D.f_coord _ _ (by simpa only [KerD45Data.F] using shape47 d) h.1 h.2
theorem lowSite47:
  ∃m:ℕ,(m=2*d.D.k i-1∨m=2*d.D.k i) ∧
  OrdinaryOrder (sf d.D i) m∧OrdinaryOrder (sh d.D i) m ∧
  (¬OrdinaryOrder (sf d.D i) (m+1)∨¬OrdinaryOrder (sh d.D i) (m+1)):=by
 by_cases z:d.D.k i=0
 ·have u:=lowEnds47 d i
  rw[z] at u
  exact ⟨0,Or.inr (by omega),fun _ _ lt=> (Nat.not_lt_zero _ lt).elim,
   fun _ _ lt=> (Nat.not_lt_zero _ lt).elim,u⟩
 obtain ⟨m,shape,fo,ho,exactm⟩:=
  raw_common_order d.D i (shape47 d) (d.exactOrder i) (by omega)
 refine ⟨m,shape,?_⟩
 rw[sfMap,shMap,ordLift47,ordLift47,ordLift47,ordLift47]
 exact ⟨fo,ho,exactm⟩
theorem twoSite47 (two:d.D.k i=2):residue (sh d.D i)=monomial 4 (a d.D i) ∧
  OrdinaryOrder (sf d.D i) 3∧OrdinaryOrder (sh d.D i) 3 ∧
  OrdinaryOrder (corrected (sf d.D i) (sh d.D i)) 5 ∧
  (¬OrdinaryOrder (sf d.D i) 5∨¬OrdinaryOrder (sh d.D i) 5):=by
 have ex:=lowEnds47 d i
 rw[two] at ex
 refine ⟨?_,?_,?_,?_,ex⟩
 ·rw[shMap,resMap47,residue,native_slope_fibre d.D i two,Polynomial.map_monomial]
 ·rw[sfMap,ordLift47]
  exact fun a b lt=> (d.D.local_biMult_f0_f1 i).1 a b (by rw[two];exact lt)
 ·rw[shMap,ordLift47]
  exact fun a b lt=> (d.D.local_biMult_f0_f1 i).2 a b (by rw[two];exact lt)
 ·rw[sfMap,shMap,correctedMap47,ordLift47]
  exact corrected_order_of_native d.D i two
theorem chart47 (clean:Clean g z):ChartNative47 d.D:=by
 obtain ⟨fc,hc,rn,rd⟩:=sizeMap47 d.D
 obtain ⟨fw,hw,infi⟩:=capped47 d clean
 have prim:=allPrim47 d clean
 exact ⟨fc,hc,rn,rd,fw,hw,infi,prim,fun i _=>lowSite47 d i,hParity47 d.D,
  fParity47 d.D,twoSite47 d,primitive47 prim,fun i j=> (fDerivative47 d.D i j).1,
  fun i j=> (fDerivative47 d.D i j).2,
  fun i hi=> (thirds47 d.D i hi (d.primitiveFibre i)).1,
  fun i hi=> (thirds47 d.D i hi (d.primitiveFibre i)).2⟩
end N47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5100
open Quintic47 (dot Pos spread dot_pos)
namespace Sphere51
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
variable {N:ℕ}
open Quintic47 (fee fee_nonneg triples cube_form form)
private theorem row60 (b:J) (z:J→ℝ) (T:Finset J) (count:T.card≤N):
  3*(∑c∈T,z c)^2≤((N:ℝ)+2)*∑c∈T,fee b c (z c):=by
 let ys:=∑c∈T,z c
 have eq (c:J):
   6*((N:ℝ)+2)*ys*z c≤((N:ℝ)+2)^2*fee b c (z c)+3*ys^2+
   (if b=c then 6*ys^2 else 0):=by
  unfold fee
  split_ifs
  ·linarith only[sq_nonneg (((N:ℝ)+2)*z c-3*ys)]
  ·linarith only[sq_nonneg (((N:ℝ)+2)*z c-ys)]
 have sum:=Finset.sum_le_sum (s:=T) fun c _=> eq c
 simp only[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  Finset.sum_ite_eq] at sum
 have ct:(T.card:ℝ)≤(N:ℝ):=by exact_mod_cast count
 have extra:(if b∈T then 6*ys^2 else 0)≤6*ys^2:=by split_ifs<;>first | exact le_rfl | positivity
 unfold ys at *
 apply (mul_le_mul_iff_right₀ (show (0:ℝ)<(N:ℝ)+2 by positivity)).mp
 linarith only[sum,extra,mul_le_mul_of_nonneg_right ct (sq_nonneg (∑c∈T,z c))]
private theorem spread60 (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤N)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  Pos S (fun i j=>((N:ℝ)+2)*dot Q f i j^3-3*D^2*dot Q f i j):=by
 intro w
 simp only[mul_sub,mul_left_comm (w _ *w _) (((N:ℝ)+2):ℝ),mul_left_comm (w _ *w _) (3*D^2),
  Finset.sum_sub_distrib,←Finset.mul_sum,cube_form,form]
 let F (b c d:J):= ∑i∈S,w i*(f i b*f i c*f i d)
 have ab (b c d:J):F b c d=F c b d:=Finset.sum_congr rfl fun i _=> by ring
 have ac (b c d:J):F b c d=F d c b:=Finset.sum_congr rfl fun i _=> by ring
 have tt (b:J): ∑c∈T,F b c c=D*(∑i∈S,w i*f i b):=by
  unfold F
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw[←diag i hi]
  unfold dot
  rw[Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _=>by ring
 have row_bound (b:J):3*D^2*(∑i∈S,w i*f i b)^2≤((N:ℝ)+2)*∑c∈Q,fee b c (F b c c):=by
  rw[mul_assoc,←mul_pow,←tt]
  apply (row60 b (fun c=>F b c c) T count).trans
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>fee_nonneg _ _ _) (by positivity)
 have both:=Finset.sum_le_sum (s:=Q) fun b _=>row_bound b
 simp only[←Finset.mul_sum] at both
 exact sub_nonneg.mpr (both.trans (mul_le_mul_of_nonneg_left (triples Q F ab ac) (by positivity)))
private theorem square60 (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤N)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  (S.card:ℝ)^2*D^2≤(N:ℝ)*(∑i∈S,∑j∈S,dot Q f i j^2):=by
 let h (i:I) (p:J×J):=f i p.1*f i p.2
 have eq (i j:I):(1:ℝ)*1*dot (Q×ˢQ) h i j=dot Q f i j^2:=by
  rw[one_mul,one_mul,pow_two]
  unfold dot
  rw[Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _=>?_
  rw[Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  simp only[h]
  ring
 have hh:=form S (Q×ˢQ) h (fun _=>1)
 simp only[eq] at hh
 simp only[one_mul,Finset.sum_product,h] at hh
 let d (a:J):=∑i∈S,f i a*f i a
 have dd:(S.card:ℝ)*D=∑a∈T,d a:=by
  unfold d
  rw[Finset.sum_comm]
  simpa only [Finset.sum_const,nsmul_eq_mul,dot] using
   Finset.sum_congr (s₁:=S) rfl (fun i hi=>(diag i hi).symm)
 have cs:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=> (1:ℝ)) d
 simp only[one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
 rw[←mul_pow,dd,hh]
 refine cs.trans (mul_le_mul (by exact_mod_cast count) ?_ (by positivity) (by positivity))
 calc
  _ ≤ ∑a∈Q,d a^2:=Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>sq_nonneg _
  _≤_:=Finset.sum_le_sum fun a ha=>Finset.single_le_sum (f:=fun b=>(∑i∈S,f i a*f i b)^2)
   (fun _ _=>sq_nonneg _) ha
def poly (s a b x:ℝ):ℝ:=(x-s)*(x^2+a*x+b)^2
def c4 (s a:ℝ):ℝ:=2*a-s
def c3 (s a b p:ℝ):ℝ:=a^2+2*b-2*a*s+p
def c2 (s a b p:ℝ):ℝ:=2*a*b-s*(a^2+2*b)+p*c4 s a
def c1 (s a b p:ℝ):ℝ:=b^2-2*a*b*s+p*c3 s a b p
def cap (M a b:ℝ):ℝ:=M*(M^2+a*M+b)^2
def level (B:ℕ) (D s M a b p:ℝ) (N:ℕ:=2097152):Prop:=
 0<D∧0≤ s∧0≤M∧0≤a∧0≤b∧((N:ℝ)+2)*p≤3*D^2∧
 0≤c4 s a∧0≤c3 s a b p∧0≤c2 s a b p∧0≤c1 s a b p∧
 (N:ℝ)*cap M a b<(B:ℝ)*(c2 s a b p*D^2-(N:ℝ)*s*b^2)
theorem upper (f:I→J→ℝ) {s a b M:ℝ}
  (sn:0≤ s) (mn:0≤M) (an:0≤a) (bn:0≤b)
  (diag:∀i∈S,dot Q f i i≤M) (pair:∀i∈S,∀j∈S,i≠j→dot Q f i j≤ s):
  (∑i∈S,∑j∈S,poly s a b (dot Q f i j))≤(S.card:ℝ)*cap M a b:=by
 have each (i:I) (hi:i∈S):(∑j∈S,poly s a b (dot Q f i j))≤cap M a b:=by
  calc
   _≤∑j∈S,if i=j then cap M a b else 0:=by
    refine Finset.sum_le_sum fun j hj=>?_
    unfold poly
    split_ifs with e
    ·subst j
     have n:0≤dot Q f i i:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
     have h:=diag i hi
     refine mul_le_mul ((sub_le_self _ sn).trans h) ?_ (sq_nonneg _) mn
     exact pow_le_pow_left₀ (by positivity) (add_le_add_left
      (add_le_add (pow_le_pow_left₀ n h _) (mul_le_mul_of_nonneg_left h an)) _) _
    ·exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair i hi j hj e)) (sq_nonneg _)
   _=cap M a b:=by simp[hi]
 simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum each
theorem cubic (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤N)
  {D p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:((N:ℝ)+2)*p≤3*D^2):
  Pos S (fun i j=>dot Q f i j^3-p*dot Q f i j):=by
 intro w
 have ha:=spread60 S Q f T sub count D diag w
 have hb:=dot_pos S Q f w
 have h:=mul_nonneg (sub_nonneg.mpr hp) hb
 have e:(∑i∈S,∑j∈S,w i*w j*(((N:ℝ)+2)*dot Q f i j^3-3*D^2*dot Q f i j))+
    (3*D^2-((N:ℝ)+2)*p)*(∑i∈S,∑j∈S,w i*w j*dot Q f i j)=
    ((N:ℝ)+2)*(∑i∈S,∑j∈S,w i*w j*(dot Q f i j^3-p*dot Q f i j)):=by
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
 apply (mul_le_mul_iff_right₀ (show (0:ℝ)<(N:ℝ)+2 by positivity)).mp
 linarith only[ha,h,e]
theorem lower (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤N)
  {D s a b p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:((N:ℝ)+2)*p≤3*D^2)
  (h4:0≤c4 s a) (h3:0≤c3 s a b p) (h2:0≤c2 s a b p) (h1:0≤c1 s a b p):
  (S.card:ℝ)^2*(c2 s a b p*D^2-(N:ℝ)*s*b^2)≤
   (N:ℝ)*(∑i∈S,∑j∈S,poly s a b (dot Q f i j)):=by
 let K (i j:I):=dot Q f i j^3-p*dot Q f i j
 have hk:Pos S K:=cubic S Q f T sub count diag hp
 have m5:=((hk.times S Q f).times S Q f) (fun _=>1)
 have m4:=(hk.times S Q f) (fun _=>1)
 have m3:=hk (fun _=>1)
 have m1:=dot_pos S Q f (fun _=>1)
 simp only[one_mul] at m5 m4 m3 m1
 have eq (i j:I):poly s a b (dot Q f i j)=
   K i j*dot Q f i j*dot Q f i j+c4 s a*(K i j*dot Q f i j)+
    c3 s a b p*K i j+c2 s a b p*(dot Q f i j)^2+c1 s a b p*dot Q f i j-s*b^2:=by
  unfold K poly c1 c2 c3 c4
  ring
 have h:=mul_le_mul_of_nonneg_left (square60 S Q f T sub count D diag) h2
 simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
  Finset.sum_const,nsmul_eq_mul]
 have nn:=Nat.cast_nonneg (α:=ℝ) N
 linarith only[mul_nonneg nn m5,mul_nonneg nn (mul_nonneg h4 m4),
  mul_nonneg nn (mul_nonneg h3 m3),mul_nonneg nn (mul_nonneg h1 m1),h]
theorem size (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤N)
  {D s M a b p:ℝ} {B:ℕ} (hl:level B D s M a b p N)
  (diag:∀i∈S,dot T f i i=D) (top:∀i∈S,dot Q f i i≤M)
  (pair:∀i∈S,∀j∈S,i≠j→dot Q f i j≤ s):S.card≤B:=by
 obtain ⟨_,sn,mn,an,bn,hp,h4,h3,h2,h1,hc⟩:=hl
 have hu:=upper S Q f sn mn an bn top pair
 have hd:=lower S Q f T sub count diag hp h4 h3 h2 h1
 have cn:0≤cap M a b:=mul_nonneg mn (sq_nonneg _)
 have gain:0≤c2 s a b p*D^2-(N:ℝ)*s*b^2:=by
  by_contra! h
  have hc':=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) B) h.le
  linarith only[hc,hc',mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) cn]
 by_contra! fail
 have bl:(B:ℝ)≤S.card:=by exact_mod_cast fail.le
 have z:0<(S.card:ℝ):=by exact_mod_cast (show 0<S.card by omega)
 have c:=mul_lt_mul_of_pos_left (hc.trans_le (mul_le_mul_of_nonneg_right bl gain)) z
 linarith only[hd,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) N),c]
/- Rescaling follows Light47.scale in gunjoh001’s PR844, with variable upper diagonal. -/
theorem scale (f:I→ J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card≤N)
  (D s M:ℤ) (B:ℕ) {a b p:ℝ} (hl:level B ((D:ℝ)/10000000000) ((s:ℝ)/10000000000) ((M:ℝ)/10000000000) a b p N)
  (diag:∀i∈S,D≤ Sphere47.gram T f i i)
  (top:∀i∈S,Sphere47.gram Q f i i≤M)
  (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q f i j≤ s) :
  S.card≤ B:=by
 let c (i:I):=Real.sqrt ((D:ℝ)/(Sphere47.gram T f i i:ℝ))
 let p (i:I) (j:J):=c i*(f i j:ℝ)/100000
 have pos (i:I) (hi:i∈S):0<(Sphere47.gram T f i i:ℝ):=by
  have d:0<(D:ℝ):=by linarith only[hl.1]
  have b:(D:ℝ)≤(Sphere47.gram T f i i:ℝ):=by exact_mod_cast diag i hi
  linarith
 have le (i:I) (hi:i∈S): c i≤1:=by
  apply Real.sqrt_le_one.mpr
  rw[div_le_iff₀ (pos i hi),one_mul]
  exact_mod_cast diag i hi
 have nonneg (i:I):0≤ c i:=Real.sqrt_nonneg _
 have eq (R:Finset J) (i j:I) :
   dot R p i j=c i*c j*(Sphere47.gram R f i j:ℝ)/10000000000:=by
  unfold dot p Sphere47.gram
  push_cast
  rw[Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _=>by ring
 have scaled (x m:ℝ) (i j:I) (hi:i∈S) (hj:j∈S) (mn:0≤ m)
   (xm:x≤ m*10000000000):c i*c j*x/10000000000≤ m:=by
  rw[div_le_iff₀ (by norm_num:(0:ℝ)<10000000000)]
  exact (mul_le_mul_of_nonneg_left xm (mul_nonneg (nonneg i) (nonneg j))).trans
   (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (nonneg j) (le i hi)).trans (le j hj)))
 apply size S Q p T sub count hl
 ·intro i hi
  have d:0<(D:ℝ):=by linarith only[hl.1]
  have t:=pos i hi
  rw[eq,←sq]
  unfold c
  rw[Real.sq_sqrt (by positivity),div_mul_cancel₀ _ t.ne']
 ·intro i hi
  rw[eq]
  apply scaled _ _ _ _ hi hi hl.2.2.1
  rw[div_mul_cancel₀ _ (by norm_num:(10000000000:ℝ)≠0)]
  exact_mod_cast top i hi
 ·intro i hi j hj ne
  rw[eq]
  apply scaled _ _ _ _ hi hj hl.2.1
  rw[div_mul_cancel₀ _ (by norm_num:(10000000000:ℝ)≠0)]
  exact_mod_cast pair i hi j hj ne
end
end Sphere51
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def Covers54 (a:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo≤z → z≤55312 →
  ∃ (s d m e:ℤ) (x y p:ℝ),m≤725000∧s≤516∧2*d+z≤871000 ∧
   499200000+2690*z≤m*1000∧10000*s≤10000*e+7*z ∧
   400000-a-z≤1000*s ∧
   Sphere51.level (B-7251) d e m x y p
def Ticket54 (a:ℤ) (B:ℕ):Prop:=
 59000000000≤B∧∀z:ℤ,0≤z → 4*a≤1000*z → z≤55312 →
  ∃ (s d m e:ℤ) (x y p:ℝ),m≤725000∧s≤516∧2*d+z≤871000 ∧
   499200000+2690*z≤m*1000∧10000*s≤10000*e+7*z ∧
   400000-a-z≤1000*s ∧
   Sphere51.level (B-7251) d e m x y p
def Credit54 (a:ℤ) (l c:ℕ):Prop:=
 4*l≤c+300∧2*l≤c∧4*a≤1000*(c:ℤ) ∧
 8100000*(l:ℤ)+10000*a≤2420250*(c:ℤ)
def Coupon54 (l c B:ℕ):Prop:=
 ∃a:ℤ,Ticket54 a B∧Credit54 a l c
private theorem start54 {a:ℤ} {B:ℕ} (lo:ℤ) (b:59000000000≤B)
  (h:lo=0∨1000*(lo-1)<4*a) (t:Covers54 a B lo):Ticket54 a B:=
 ⟨b,fun z zn za zu=>t z (by omega) zu⟩
private theorem end54 {a:ℤ} {B:ℕ}:Covers54 a B 55313:=by
 intro z l u
 omega
private def check54 (a:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x-e
 let c3:=x^2+2*y-2*x*e+p
 let c2:=2*x*y-e*(x^2+2*y)+p*c4
 let c1:=y^2-2*x*y*e+p*c3
 decide (m≤725000∧s≤516∧2*d+hi≤871000 ∧
  499200000+2690*hi≤m*1000∧10000*s≤10000*e+7*lo ∧
  400000-a-lo≤1000*s ∧
  0<d∧0≤e∧0≤m∧0≤x∧0≤y∧2097154*p≤3*d^2 ∧
  0≤c4∧0≤c3∧0≤c2∧0≤c1 ∧
  2097152*(m*(m^2+x*m+y)^2)<((B-7251:ℕ):ℤ)*(c2*d^2-2097152*e*y^2))
private theorem step54 {a:ℤ} {B:ℕ} {lo:ℤ} (hi s d m e x y p:ℤ)
  (v:check54 a B lo hi s d m e x y p=true) (t:Covers54 a B (hi+1)):Covers54 a B lo:=by
 intro z hz zu
 by_cases h:z≤hi
 case neg=>exact t z (by omega) zu
 simp only[check54,decide_eq_true_eq] at v
 obtain ⟨u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by omega,?_⟩
 unfold Sphere51.level Sphere51.cap Sphere51.c1 Sphere51.c2 Sphere51.c3 Sphere51.c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact_mod_cast en
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·exact_mod_cast c4
 ·exact_mod_cast c3
 ·exact_mod_cast c2
 ·exact_mod_cast c1
 ·exact_mod_cast top
theorem ticket54_neg:Ticket54 (-23779) 13490000000000000:=by
 refine start54 0 (by decide) (by decide) ?_
 refine step54 28604 424 421198 576145 424 753 65641 253783 (by decide +kernel) ?_
 refine step54 51216 396 409892 636972 376 983 129333 240342 (by decide +kernel) ?_
 refine step54 55312 373 407844 647990 338 1534 280655 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_0:Ticket54 (0) 8880000000000000:=by
 refine start54 0 (by decide) (by decide) ?_
 refine step54 28411 400 421294 575626 400 897 105157 253899 (by decide +kernel) ?_
 refine step54 51050 372 409975 636525 353 1272 208653 240439 (by decide +kernel) ?_
 refine step54 55312 349 407844 647990 314 2578 571880 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_16329:Ticket54 (16329) 6580000000000000:=by
 refine start54 66 (by decide) (by decide) ?_
 refine step54 27502 384 421749 573181 384 1039 144673 254448 (by decide +kernel) ?_
 refine step54 51240 357 409880 637036 338 1584 295314 240328 (by decide +kernel) ?_
 refine step54 55312 333 407844 647990 298 4961 1241270 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_25464:Ticket54 (25464) 5480000000000000:=by
 refine start54 102 (by decide) (by decide) ?_
 refine step54 26703 375 422148 571032 375 1144 174259 254929 (by decide +kernel) ?_
 refine step54 51352 348 409824 637337 330 1833 364762 240262 (by decide +kernel) ?_
 refine step54 55312 324 407844 647990 289 10674 2850342 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_25057:Ticket54 (25057) 5500000000000000:=by
 refine start54 101 (by decide) (by decide) ?_
 refine step54 26801 375 422099 571295 375 1144 174218 254870 (by decide +kernel) ?_
 refine step54 50786 349 410107 635815 331 1804 356894 240594 (by decide +kernel) ?_
 refine step54 55312 325 407844 647990 290 9530 2526712 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_39075:Ticket54 (39075) 4050000000000000:=by
 refine start54 157 (by decide) (by decide) ?_
 refine step54 25371 361 422814 567448 361 1362 236372 255734 (by decide +kernel) ?_
 refine step54 51344 336 409828 637316 319 2349 509658 240267 (by decide +kernel) ?_
 refine step54 55312 310 407844 647990 275 7946433927 2291876391300 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_33222:Ticket54 (33222) 4570000000000000:=by
 refine start54 133 (by decide) (by decide) ?_
 refine step54 25630 367 422685 568145 367 1261 207527 255578 (by decide +kernel) ?_
 refine step54 49977 342 410511 633639 325 2063 429720 241068 (by decide +kernel) ?_
 refine step54 55312 317 407844 647990 283 51320 14307027 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_51807:Ticket54 (51807) 2850000000000000:=by
 refine start54 208 (by decide) (by decide) ?_
 refine step54 23056 348 423972 561221 348 1679 327826 257137 (by decide +kernel) ?_
 refine step54 50407 326 410296 634795 310 3128 729696 240816 (by decide +kernel) ?_
 refine step54 55312 298 407844 647990 263 7971402112 2404015161104 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_46455:Ticket54 (46455) 3370000000000000:=by
 refine start54 186 (by decide) (by decide) ?_
 refine step54 24136 354 423432 564126 354 1517 280875 256482 (by decide +kernel) ?_
 refine step54 50845 330 410077 635974 314 2729 616720 240559 (by decide +kernel) ?_
 refine step54 55312 303 407844 647990 268 7949827659 2352707351435 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_72443:Ticket54 (72443) 1410000000000000:=by
 refine start54 290 (by decide) (by decide) ?_
 refine step54 18561 328 426219 549130 328 2700 626435 259870 (by decide +kernel) ?_
 refine step54 50182 309 410409 634190 297 6009 1544506 240948 (by decide +kernel) ?_
 refine step54 55312 278 407844 647990 243 7950312454 2594676309992 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_92066:Ticket54 (92066) 400000000000000:=by
 refine start54 369 (by decide) (by decide) ?_
 refine step54 13084 308 428958 534396 308 7563 2066088 263220 (by decide +kernel) ?_
 refine step54 52730 295 409135 641044 286 21466 5910876 239455 (by decide +kernel) ?_
 refine step54 55312 256 407844 647990 220 8063517772 2907100878551 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_143569:Ticket54 (143569) 10000000000000:=by
 refine start54 575 (by decide) (by decide) ?_
 refine step54 55312 256 407844 647990 256 7956857535 2465093446083 237946 (by decide +kernel) ?_
 exact end54
theorem ticket54_186596:Ticket54 (186596) 90000010000:=by
 refine start54 747 (by decide) (by decide) ?_
 refine step54 55312 213 407844 647990 213 7957827132 2962560884888 237946 (by decide +kernel) ?_
 exact end54
