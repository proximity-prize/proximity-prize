import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticCap47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveTFit47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCollisionMove47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part2
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT3Part3
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarListDeg23_6410
import ProximityPrize.SubmissionBinaryLower.GroupOfLargeScalar6430
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

open Quintic47 (dot Pos spread dot_pos square)
section
namespace Light47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)

def phi (s x:ℝ):=x^2*(x-s)*(x+s)^2

theorem upper (s:ℝ) (sn:0≤ s) (sl:s≤600)
    (diag:∀i∈S,dot Q f i i≤610000)
    (pair:∀i∈S,∀j∈S,i≠j→ dot Q f i j≤ s) :
    (∑i∈S,∑j∈S,phi s (dot Q f i j)) ≤ (S.card:ℝ)*(610000^3*610600^2) := by
  have hp (i:I) (hi:i∈S) : (∑j∈S,phi s (dot Q f i j))≤610000^3*610600^2 := by
    calc
      _ ≤ ∑j∈S,if i=j then (610000:ℝ)^3*610600^2 else 0 := by
        refine Finset.sum_le_sum fun j hj=>?_
        unfold phi
        split_ifs with h
        · subst j
          have a := diag i hi
          have b : 0≤ dot Q f i i:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
          refine mul_le_mul ?_ ?_ (sq_nonneg _) (by norm_num)
          · calc
              _ ≤ dot Q f i i^2*dot Q f i i := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
              _ = dot Q f i i ^3 := by ring
              _ ≤ _ := pow_le_pow_left₀ b a _
          · exact pow_le_pow_left₀ (by linarith) (by linarith) _
        · exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (pair _ hi _ hj h)))
            (sq_nonneg _)
      _ = _ := by simp [hi]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hp

theorem lower (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D:ℝ) (diag:∀i∈S,dot T f i i=D)
    (s:ℝ) (sn:0≤ s) (sq:0≤3*D^2-2097154*s^2) :
    (3*D^2-2097154*s^2)*s*((S.card:ℝ)^2*D^2) ≤
      2097152*2097154*(∑i∈S,∑j∈S,phi s (dot Q f i j)) := by
  let G:=dot Q f
  let A (i j:I) := 2097154*G i j^3-3*D^2*G i j
  have ap : Pos S A:=spread S Q f T sub count D diag
  have ga:=ap.times S Q f
  have tg:=ga.times S Q f
  have cg:=((dot_pos S Q f).times S Q f).times S Q f
  let e:=3*D^2-2097154*s^2
  have eq (i j:I) : 2097154*phi s (G i j) =
      A i j*G i j*G i j+s*(A i j*G i j)+e*(G i j*G i j*G i j)+e*s*(G i j)^2 := by
    unfold A e phi
    ring
  have gt := tg (fun _=>1)
  have gs := ga (fun _=>1)
  have ct := cg (fun _=>1)
  simp only [one_mul] at gt gs ct
  have slice : e*s*(∑i∈S,∑j∈S,G i j^2) ≤ 2097154*(∑i∈S,∑j∈S,phi s (G i j)) := by
    conv_rhs => rw [Finset.mul_sum]; enter [2,i]; rw [Finset.mul_sum]
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum]
    exact le_add_of_nonneg_left (add_nonneg (add_nonneg gt (mul_nonneg sn gs)) (mul_nonneg sq ct))
  have base:=square S Q f T sub count D diag
  have cost : 0≤ e*s:=mul_nonneg sq sn
  have bound:=mul_le_mul_of_nonneg_left base cost
  change e*s*_ ≤ 2097152*2097154*(∑i∈S,∑j∈S,phi s (G i j))
  unfold G at *
  linarith only [bound,slice]

end
end Light47

namespace Light47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)

def level (B:ℕ) (D s:ℝ) : Prop :=
  0< D ∧ 0≤ s ∧ s≤600 ∧ 0≤3*D^2-2097154*s^2 ∧
  2097152*2097154*(610000^3*610600^2) <
    (3*D^2-2097154*s^2)*s*D^2*B

theorem size (f:I→ J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D s:ℝ) (B:ℕ) (hl:level B D s)
    (diag:∀i∈S,dot T f i i=D)
    (top:∀i∈S,dot Q f i i≤610000)
    (pair:∀i∈S,∀j∈S,i≠j→ dot Q f i j≤ s) :
    S.card≤ B := by
  obtain ⟨dn,sn,sl,qp,crit⟩:=hl
  have ub:=upper S Q f s sn sl top pair
  have lb:=lower S Q f T sub count D diag s sn qp
  by_contra fail
  have cap:(B:ℝ)< S.card:=by exact_mod_cast not_le.mp fail
  rcases Nat.eq_zero_or_pos S.card with z|hz
  · omega
  have pz : 0<(S.card:ℝ) := by exact_mod_cast hz
  have below:=mul_lt_mul_of_pos_right crit (show 0<(S.card:ℝ) by linarith)
  have above:=mul_le_mul_of_nonneg_left cap.le (show 0≤(3*D^2-2097154*s^2)*s*D^2*S.card
    from mul_nonneg (mul_nonneg (mul_nonneg qp sn) (sq_nonneg _)) (by positivity))
  linarith only [ub,lb,below,above]

theorem scale (f:I→ J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D s:ℤ) (B:ℕ) (hl:level B ((D:ℝ)/10000000000) ((s:ℝ)/10000000000))
    (diag:∀i∈S,D≤ Sphere47.gram T f i i)
    (top:∀i∈S,Sphere47.gram Q f i i≤6100000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q f i j≤ s) :
    S.card≤ B := by
  let c (i:I) := Real.sqrt ((D:ℝ)/(Sphere47.gram T f i i:ℝ))
  let p (i:I) (j:J):=c i*(f i j:ℝ)/100000
  have pos (i:I) (hi:i∈S) : 0<(Sphere47.gram T f i i:ℝ) := by
    have d:0<(D:ℝ):=by linarith only [hl.1]
    have b : (D:ℝ)≤(Sphere47.gram T f i i:ℝ):=by exact_mod_cast diag i hi
    linarith
  have le (i:I) (hi:i∈S): c i≤1 := by
    apply Real.sqrt_le_one.mpr
    rw [div_le_iff₀ (pos i hi),one_mul]
    exact_mod_cast diag i hi
  have nonneg (i:I):0≤ c i:=Real.sqrt_nonneg _
  have eq (R:Finset J) (i j:I) :
      dot R p i j=c i*c j*(Sphere47.gram R f i j:ℝ)/10000000000 := by
    unfold dot p Sphere47.gram
    push_cast
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun k _=>by ring
  have scaled (x m:ℝ) (i j:I) (hi:i∈S) (hj:j∈S) (mn:0≤ m)
      (xm:x≤ m*10000000000) : c i*c j*x/10000000000≤ m := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<10000000000)]
    exact (mul_le_mul_of_nonneg_left xm (mul_nonneg (nonneg i) (nonneg j))).trans
      (mul_le_of_le_one_left (by positivity)
        (mul_le_one₀ (le i hi) (nonneg j) (le j hj)))
  apply size S Q p T sub count _ _ _ hl
  · intro i hi
    have d:0<(D:ℝ):=by linarith only [hl.1]
    have t:=pos i hi
    rw [eq,←sq]
    unfold c
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ t.ne']
  · intro i hi
    rw [eq]
    apply scaled _ _ _ _ hi hi (by norm_num)
    norm_num
    exact_mod_cast top i hi
  · intro i hi j hj ne
    rw [eq]
    apply scaled _ _ _ _ hi hj hl.2.1
    rw [div_mul_cancel₀ _ (by norm_num : (10000000000:ℝ)≠0)]
    exact_mod_cast pair i hi j hj ne

end
end Light47

namespace Light47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)

private theorem num (D s u b k:ℝ) (B:ℕ)
    (du:D=435500-0.5*u) (su:s=b-0.0007*u) (n:0≤ u) (l:u≤57222)
    (lo:380≤ b) (hi:b≤530)
    (cn:0≤ k) (c0:k≤3*435500^2-2097154*b^2)
    (c1:k≤3*(435500-0.5*57222)^2-2097154*(b-0.0007*57222)^2)
    (big:2097152*2097154*(610000^3*610600^2)< k*(b-41)*406000^2*(B:ℝ)) :
    level B D s := by
  have a:406000≤ D:=by linarith
  have hb:0≤ b-41:=by linarith
  have hbs:b-41≤ s:=by linarith
  have c:k≤3*D^2-2097154*s^2 := by
    rw [du,su]
    linarith only [mul_le_mul_of_nonneg_left c0 (sub_nonneg.mpr l),mul_le_mul_of_nonneg_left c1 n,
      mul_nonneg n (sub_nonneg.mpr l)]
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  have p := mul_le_mul c hbs hb (by linarith)
  have q:=mul_le_mul p (pow_le_pow_left₀ (by norm_num) a 2) (by positivity) (le_trans (mul_nonneg cn hb) p)
  exact lt_of_lt_of_le big (mul_le_mul_of_nonneg_right q (by positivity))


def Tier (s:ℤ) (B:ℕ) : Prop :=
  (s=516 ∧ 489000000000000000≤ B) ∨
  (s=510 ∧ 489000000000000000≤ B) ∨
  (s=501 ∧ 274000000000000000≤ B) ∨
  (s=486 ∧ 164000000000000000≤ B) ∨
  (s=452 ∧ 93000000000000000≤ B) ∨
  (s=397 ∧ 66000000000000000≤ B)

private theorem level_num (u s:ℤ) (B:ℕ) (n:0≤ u) (l:u≤57222) (t:Tier s B) :
    level B (((4355000000000000-5000000000*u:ℤ):ℝ)/10000000000)
      (((s*10000000000-7000000*u:ℤ):ℝ)/10000000000) := by
  have p : 0≤(u:ℝ):=by exact_mod_cast n
  have q : (u:ℝ)≤57222:=by exact_mod_cast l
  rcases t with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
  · have c : (489000000000000000:ℝ)≤(B:ℝ):=by exact_mod_cast z
    apply num _ _ u 516 10600000000 B (by push_cast;ring) (by push_cast;ring) p q <;> first | norm_num1; done | linarith only [c]
  · have c : (489000000000000000:ℝ)≤(B:ℝ):=by exact_mod_cast z
    apply num _ _ u 510 23500000000 B (by push_cast;ring) (by push_cast;ring) p q <;> first | norm_num1; done | linarith only [c]
  · have c : (274000000000000000:ℝ)≤(B:ℝ):=by exact_mod_cast z
    apply num _ _ u 501 42500000000 B (by push_cast;ring) (by push_cast;ring) p q <;> first | norm_num1; done | linarith only [c]
  · have c : (164000000000000000:ℝ)≤(B:ℝ):=by exact_mod_cast z
    apply num _ _ u 486 73600000000 B (by push_cast;ring) (by push_cast;ring) p q <;> first | norm_num1; done | linarith only [c]
  · have c : (93000000000000000:ℝ)≤(B:ℝ):=by exact_mod_cast z
    apply num _ _ u 452 140500000000 B (by push_cast;ring) (by push_cast;ring) p q <;> first | norm_num1; done | linarith only [c]
  · have c : (66000000000000000:ℝ)≤(B:ℝ):=by exact_mod_cast z
    apply num _ _ u 397 229400000000 B (by push_cast;ring) (by push_cast;ring) p q <;> first | norm_num1; done | linarith only [c]

theorem cardinal (f:I→ J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (s:ℤ) (B:ℕ) (tier:Tier s B) (u:ℤ) (n:0≤ u) (l:u≤57222)
    (diag:∀i∈S,4355000000000000-5000000000*u≤ Sphere47.gram T f i i)
    (top:∀i∈S,Sphere47.gram Q f i i≤6100000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q f i j≤ s*10000000000-7000000*u) :
    S.card≤ B := by
  exact scale S Q f T sub count _ _ _ (level_num u s B n l tier) diag top pair

end
end Light47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

section
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L} 

namespace Ledger
variable (b:Ledger U D P S r t u g ix) (w:Ground M U D P S r t u g)


def tier (D:KerD45Data) (s:ℤ) (B:ℕ) : Prop :=
  (s=225 ∧ 90000000000≤ B) ∨ Quintic47.Tier s B ∨ (bad D≤24000 ∧ Light47.Tier s B)

include a b w
theorem mass (ct:ChartNative47 D) (ar:Area D)
    (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤20000)
    (s:ℤ) (B:ℕ) (sl:s≤516) (ts:tier D s B)
    (ok:rate D t r.natDegree t.natDegree u.natDegree ix loss s) :
    U.card≤ B+7251 := by
  let V:=U.filter fun j=>good D P S t j≤1480000
  let W:=U.filter fun j=>¬good D P S t j≤1480000
  have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
  have up:=b.top a w ct ok ar span sl
  have edge:=b.side a w ct ok
  have hi:W.card≤7251:=by
    apply Quintic47.high W (b.sites M) b.row
    · exact fun i hi=>(up i (Finset.mem_filter.mp hi).1).1
    intro i hi j hj ne
    obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
    obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
    exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
  have lo:V.card≤ B:=by
    have regular:=(reg_card ar).2
    have bound:(targets D).card≤2097152:=Finset.card_image_le.trans regular
    have small:(bad D:ℤ)≤57222:=by exact_mod_cast bad_cap ar
    have lower (j:K) (hj:j∈V) :=b.diag j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    have upper (j:K) (hj:j∈V):=up j (Finset.mem_filter.mp hj).1
    have pair (i:K) (hi:i∈V) (j:K) (hj:j∈V) (ne:i≠j):=
      (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1
    rcases ts with ⟨eq,bb⟩|t|⟨low,t⟩
    · refine le_trans (cardinal V (b.sites M) b.row (targets D) (b.sub w) bound ?_ ?_ ?_) bb
      · intro j hj; have :=lower j hj; omega
      · intro j hj; exact (upper j hj).1.trans (by decide)
      · intro i hi j hj ne; have :=pair i hi j hj ne;omega
    · exact Quintic47.cardinal V _ b.row _ (b.sub w) bound s B t (bad D) (by omega) small lower
        (fun i hi=>(upper i hi).1) pair
    · exact Light47.cardinal V _ b.row _ (b.sub w) bound s B t (bad D) (by omega) small lower
        (fun i hi=>(upper i hi).2 low) pair
  omega

end Ledger

end
end Graph47
end
section
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

theorem ready_zero (ct:ChartNative47 D) : InfReady D 0 := by
  have gl : ∀j:Fin 3,D.gj j ≠ 0 →
      (D.gj j).natDegree+2*j.val*1048575≤ N47.H D := by
    intro j n
    have eq:(h D).coeff (2*j.val)=(D.gj j).map ι:= by
      rw [h,coeff_map,D.f1_coeff_even]
      rfl
    have m:(h D).coeff (2*j.val)≠0:=eq.symm ▸ (map_ne_zero n (f:=ι))
    have lw:=ct.hw _ m
    rw [eq,natDegree_map] at lw
    exact lw
  have w:5242875≤ D.W_F+1:=D.hWF_lo
  apply infReady47 ct (by decide)
  · have two:=gl 2 D.g2_ne_zero
    change (D.gj 2).natDegree+4*1048575≤ D.W_F-1048574 at two
    omega
  by_cases n:D.gj 1=0
  · rw [n,natDegree_zero]
    omega
  have one:=gl 1 n
  change (D.gj 1).natDegree+2*1048575≤ D.W_F-1048574 at one
  omega

theorem scalar (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
    (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative ∧ D.f1.eval (P y)≠0)
    (fits:∀y∈U,1479141≤(fitsProjective47 D (P y) 1 1).card+loss) :
    Graph47 D U P (fun _=>1) 1 1 1 1 0 loss := by
  refine ⟨one_ne_zero,one_ne_zero,one_ne_zero,one_ne_zero,one_dvd _,one_dvd _,
    isCoprime_one_left,isCoprime_one_left,by simp,by simp,by simp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    exact ⟨one_ne_zero,le_rfl,isCoprime_one_left,isCoprime_one_left,isCoprime_one_left,isCoprime_one_left⟩
  · exact fun _ _=>isCoprime_one_right
  · simpa only [natDegree_one,add_zero] using deg
  · intro j hj
    obtain ⟨e,n⟩:=graph j hj
    rw [one_mul,cOne,hOne,e,mul_comm (P j).derivative,CharTwo.add_self_eq_zero]
    exact ⟨rfl,n⟩
  · exact fun j _=>⟨liftH D (P j) (1*1),by simp,isCoprime_one_right⟩
  · exact fun j _=>⟨liftH D (P j) (1*1),by simp,isCoprime_one_right⟩
  · simpa only [one_mul] using fits
  · intro j hj k hk ne
    rw [mul_one,mul_one,←CharTwo.sub_eq_add]
    exact ⟨sub_ne_zero.mpr (inj.ne hj hk ne),one_dvd _⟩

theorem reach (D:KerD45Data) (m:ℕ) :
    LayerCap47 m≤516 ∧ 7251≤ LayerBound47 m ∧
    Ledger.tier D (LayerCap47 m) (LayerBound47 m-7251) := by
  unfold LayerCap47 LayerBound47 Ledger.tier Quintic47.Tier
  split_ifs <;> omega
end
end Graph47
end
section
theorem layer47 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
    (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative ∧ D.f1.eval (P y)≠0)
    (m loss:ℕ)
    (fits:∀y∈U,1479141≤(fitsProjective47 D (P y) 1 1).card+loss)
    (lm:loss≤ D.n0) (b:LayerBudget47 D m loss) :
    U.card≤ LayerBound47 m := by
  obtain ⟨le,lo,tier⟩:=Graph47.reach D m
  have a:=Graph47.scalar inj deg graph fits
  obtain ⟨e⟩:=a.ledger ct cap (Graph47.ready_zero ct)
  obtain ⟨M,w⟩:=Graph47.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
    (r:=1) (t:=1) (u:=1) (g:=1)
  have pay: Graph47.Ledger.rate D 1 0 0 0 0 loss (LayerCap47 m) := by
    have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
    unfold Graph47.Ledger.rate
    rw [hx]
    unfold LayerBudget47 at b
    omega
  have sp:3*((1:K[X]).natDegree+(1:K[X]).natDegree+0)+2*loss≤20000:=by
    simp only [natDegree_one]
    have :=ar.low
    omega
  have h:=e.mass a w ct ar sp _ _ le tier (by simpa only [natDegree_one] using pay)
  exact h.trans (Nat.sub_add_cancel lo).le
end
section
private theorem moving_count47 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (p:Projective47 D U P S r t u ix loss)
    (tp:TInput47 D t) (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
    (small:t.natDegree+ix≤9000)
    (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤20000)
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (s:ℤ) (B:ℕ) (sl:s≤516) (ts:Graph47.Ledger.tier D s B)
    (ok:Graph47.Ledger.rate D t r.natDegree t.natDegree u.natDegree ix loss s) :
    U.card≤ B+45000 := by
  obtain ⟨V,_,sz,A,C,h,a⟩:=normalizeGraph47 ct tp p pair
  obtain ⟨e⟩:=a.ledger ct cap (Graph47.infReady47 ct (by omega) ha hb)
  obtain ⟨M,w⟩:=Graph47.ground (U:=V) (D:=D) (P:=A) (S:=C)
    (r:=r) (t:=t) (u:=u) (g:=h)
  have :=e.mass a w ct ar span s B sl ts ok
  omega

theorem projective47 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (p:Projective47 D U P S r t u ix (loss+Tloss47 D t))
    (b:ProjectiveFit47 D t r.natDegree u.natDegree ix loss)
    (tp:TInput47 D t) (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)) :
    U.card≤1650000000000000000 := by
  refine le_trans (moving_count47 ct cap ar p tp pair (by have:=b.size;omega)
    b.span b.ha b.hb 516 1600000000000000000 (by decide)
    (.inr (.inl (.inl ⟨rfl,le_refl _⟩))) ?_) (by decide)
  have :=b.ok
  unfold Graph47.Ledger.rate
  omega

theorem projectiveAb47 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (p:Projective47 D U P S r t u ix loss)
    (b:ProjectiveLoss47 D r.natDegree t.natDegree u.natDegree ix loss)
    (tp:TInput47 D t) (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
    (improved:325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+
      7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
      8223387500*(r.natDegree:ℤ)+9665000000*(t.natDegree:ℤ)+8580000000*(ix:ℤ)+
      1086000000*((HeightSlack47 D ix:ℤ)+(u.natDegree:ℤ))+8451200000*(loss:ℤ) ≤ 5010000000000) :
    U.card≤275000000000000000 := by
  refine le_trans (moving_count47 ct cap ar p tp pair (by have:=b.size;omega)
    b.span b.ha b.hb 501 274000000000000000 (by decide)
    (.inr (.inl (.inr (.inr (.inl ⟨rfl,le_refl _⟩))))) ?_) (by decide)
  unfold Graph47.Ledger.rate
  omega

theorem projectiveTag47 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (p:Projective47 D U P S r t u ix loss)
    (b:ProjectiveLoss47 D r.natDegree t.natDegree u.natDegree ix loss)
    (tp:TInput47 D t) (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
    (improved:24000≤ B6407H16Total.nativeExceptional D+D.n0+D.n1+D.n3 →
      325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+
      7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
      8223387500*(r.natDegree:ℤ)+9665000000*(t.natDegree:ℤ)+8580000000*(ix:ℤ)+
      1086000000*((HeightSlack47 D ix:ℤ)+(u.natDegree:ℤ))+8451200000*(loss:ℤ) ≤ 5100000000000) :
    U.card≤490000000000000000 := by
  rcases le_total (Graph47.Ledger.bad D) 24000 with low|high
  · refine le_trans (moving_count47 ct cap ar p tp pair (by have:=b.size;omega)
      b.span b.ha b.hb 516 489000000000000000 (by decide)
      (.inr (.inr ⟨low,.inl ⟨rfl,le_refl _⟩⟩)) ?_) (by decide)
    have :=b.ok
    unfold Graph47.Ledger.rate
    omega
  · refine le_trans (moving_count47 ct cap ar p tp pair (by have:=b.size;omega)
      b.span b.ha b.hb 510 489000000000000000 (by decide)
      (.inr (.inl (.inr (.inl ⟨rfl,le_refl _⟩)))) ?_) (by decide)
    have :=improved high
    unfold Graph47.Ledger.rate
    omega
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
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

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
def gate47 (D:KerD45Data) (loss J:ℕ) : Prop :=
  (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ)+200000*(J:ℤ) ≤29987053000+119748*(D.n3:ℤ))
  ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ)+200000*(J:ℤ) ≤29989006000+119716*(D.n3:ℤ))

theorem pr_cut (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card)
    (gate:∀z h, Tangent47.Fits1 (x.d z h).D (Tloss47 (x.d u.z u.hz.mem).D v.t)) :
    let D:=(x.d u.z u.hz.mem).D
    ∃loss≤ D.n0,gate47 D loss (Tloss47 D v.t) ∧ ∀y∈W,(u.lost x y).card≤ loss+Tloss47 D v.t := by
  let L:=fun y:K=>((Az y).filter fun i=>g.k i=0).card
  have lab (y:K) (hy:y∈S) : L y=(x.d y hy).D.a0 := by
    unfold a0
    rw [(x.d y hy).fitSet,(x.d y hy).orders]
  obtain ⟨y,hy,maxi⟩:=Finset.exists_max_image W L (Finset.card_pos.mp (by omega:0< W.card))
  have a:=(all y hy).good.mem
  dsimp only
  refine ⟨L y,?_,?_,?_⟩
  · unfold L n0
    rw [(x.d u.z u.hz.mem).orders]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · have pay:=gate y a
    unfold Tangent47.Fits1 at pay
    unfold gate47
    rw [lab y a]
    unfold n0 n1 n3 at pay ⊢
    rw [(x.d y a).orders,(x.d y a).weight] at pay
    rw [(x.d u.z u.hz.mem).orders,(x.d u.z u.hz.mem).weight]
    omega
  · intro l hl
    have le:=maxi l hl
    rw [lab l (all l hl).good.mem] at le
    exact (u.lost_sharp x hq ch all sz l hl).trans (Nat.add_le_add_right le _)

end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R Sphere47
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
theorem ab_small (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
    (side:AbSide47 x p B) : W.card≤275000000000000000 := by
  obtain ⟨U,V,hu,ur,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have a:=all y hy
  obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
  obtain ⟨s',_,bt⟩:=side.2 y a.good
  have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have b':Agree w y s':=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have cop:IsCoprime (p.r u.z) (delta s'*p.r y*v.t) := by
    rw [←bt]
    exact (a.rb.mul_right a.sr.symm).mul_right ch.rt
  have pd:=ab_eff t le_rfl _ (fun r=>u.op_height b a.mem b' cop hu ur r (x.high u.z u.hz.mem))
  obtain ⟨ha,hb⟩:=u.pr_ha x ch
  obtain ⟨bud,imp⟩:=ab_price47 t _ _ _ _ (_+v.t.natDegree) le_rfl ha hb pd
  have data:=u.pr_data x hq ch all sz inj hu ur hc (fun l _=>u.lost_le x hq ch all sz l)
  exact projectiveAb47 (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
    data bud (u.pr_t x hq ch) (fun _ _ _ _ ne=>u.pr_cop hq ch ne) imp


theorem g_small (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
    (side:SideG x p B)
    (gate:∀z h, Tangent47.Fits1 (x.d z h).D (Tloss47 (x.d u.z u.hz.mem).D v.t)) :
    W.card≤1650000000000000000 ∧
    (v.t.natDegree=0 → v.V.natDegree≤1048575+(p.r u.z).natDegree →
      W.card≤490000000000000000) := by
  obtain ⟨U,V,hu,ur,hc⟩:=separate (p.r u.z) (j.h u.z) (j.hn u.z u.hz.mem) _ u.hz.hw
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have a:=all y hy
  obtain ⟨s,t⟩:=side.1 u.z u.hz.mem
  obtain ⟨m,sp,bt⟩:=side.2 y a.good
  have b:Agree w u.z s:=⟨x.a _ _,x.b _ _,x.c _ _,x.m1 _ _,x.m2 _ _⟩
  have c:IsCoprime (p.r u.z) (p.wj47 y m):=bt ▸ a.rb
  have flat:p.d y u.z=0:=by
    unfold LinearJet.Pencil.d
    rw [mul_comm]
    exact u.flat y a.mem
  obtain ⟨ha,hb⟩:=u.pr_ha x ch
  obtain ⟨loss,lm,gt,lf⟩:=u.pr_cut x hq ch all sz gate
  have tp:=u.pr_t x hq ch

  have bud:=sp.move_fit_budget47 b t.1 u.hz flat c tp ch.rt hu hc ur _ ha hb t.2 loss lm gt
  have data:=u.pr_data x hq ch all sz inj hu ur hc lf
  have pair:∀i∈W,∀l∈W,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
    fun _ _ _ _ ne=>u.pr_cop hq ch ne
  refine ⟨projective47 (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
    data bud tp pair,?_⟩
  intro dt dv
  have dz:Tloss47 (x.d u.z u.hz.mem).D v.t=0:=by
    have :=Tloss47_t (x.d u.z u.hz.mem).D v.tn
    omega
  have iz:excess v u.z=0:=by unfold excess;norm_num [wY];omega
  rw [dz,Nat.add_zero] at data
  unfold gate47 at gt
  rw [dz] at gt
  simp only [Nat.cast_zero,mul_zero,add_zero] at gt
  have b1:=sp.move_loss_budget47 b t.1 u.hz flat c tp ch.rt hu hc ur _ ha hb t.2 loss lm gt
  have b2:=sp.move_tag_budget47 b t.1 u.hz flat c tp ch.rt hu hc ur _ ha hb t.2 loss lm gt dt iz
  exact projectiveTag47 (x.chart u.z u.hz.mem) (x.kcap u.z u.hz.mem) (x.area u.z u.hz.mem)
    data b1 tp pair b2

end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

namespace LinearJet.Pencil.Reduced
open Sphere47
def CoverJoint47 : Prop :=
  ∀{u₀ u₁:I→ K} {q:ℕ} {S:Finset K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
    {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced} {B:K→ K[X]} {U:Finset K},
    ∀u:v.Equiv w,∀x:Pin f w g P Az,q=1∨q=2→ ResidualWindow g→
    (∀y∈U,u.Admit B g y)→1000≤ U.card→
    Tloss47 (x.d u.z u.hz.mem).D v.t ≤ (Tangent47.Joint47 g).card

theorem finishJoint47 (cover:CoverJoint47) : Bound47Joint := by
  intro u₀ u₁ q S g P Az f w j p v hq hd wide win x B rate side u ch U all
  by_cases sz:1000≤ U.card
  · have cov:=cover u x hq win all sz
    by_cases inj:Set.InjOn u.tag47 U
    · refine ⟨∅,Finset.empty_subset _,?_,by simp⟩
      rcases side with ⟨s,a,rfl⟩|⟨s,rfl⟩
      · have b:=(u.g_small x hq ch all (by omega) inj s (fun z h=>(a z h).mono cov)).1
        omega
      · have b:=u.ab_small x hq ch all (by omega) inj s
        omega
    · refine collisionAffine47 @layer47 hq hd wide win x rate ?_ u ch U all inj ?_
      · rcases side with ⟨s,a,r⟩|r
        · exact Or.inl ⟨s,fun z h=>(a z h).fits47,r⟩
        · exact Or.inr r
      · intro dt dv W sub iw
        have aw:∀y∈W,u.Admit B g y:=fun y hy=>all y (sub hy)
        by_cases big:6≤ W.card
        · rcases side with ⟨s,a,rfl⟩|⟨s,rfl⟩
          · rw [if_pos rfl]
            exact (u.g_small x hq ch aw big iw s (fun z h=>(a z h).mono cov)).2 dt dv
          · rw [if_neg (by decide)]
            exact u.ab_small x hq ch aw big iw s
        · split <;> omega
  · exact ⟨U,Finset.Subset.refl _,by omega,(Finset.card_image_le.trans (by omega))⟩

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

theorem shift_contact47 (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V) :
    p.con w a (u.shift47 a y) (u.denom y)=0 := by
  have E:=u.pull a ha (u.numer y) (u.denom y)
  rw [u.imagecon x hy,mul_zero,u.shift_compose47 a y] at E
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (show
    j.h u.z^2*(u.denom u.z^6*p.con w a (u.shift47 a y) (u.denom y))=0 by
    rw [←p.con_mul]
    exact E)).resolve_left (pow_ne_zero 2 (j.hn u.z u.hz.mem)))).resolve_left (pow_ne_zero 6 u.dn0)

theorem joint_comp47 (a₀:K) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t) {a b:K} (ne:a≠b) :
    IsCoprime v.t (u.shift47 a₀ a*p.r b-u.shift47 a₀ b*p.r a) := by
  have ee : u.shift47 a₀ a*p.r b-u.shift47 a₀ b*p.r a=p.r a₀*u.det47 a b := by
    apply mul_right_cancel₀ v.tn
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_mul,mul_assoc,mul_assoc]
    exact (u.shift_cross47 a₀ a b).trans (by unfold denom;ring)
  rw [ee]
  apply rt.symm.mul_right
  have h : IsUnit (C (a^q)+C (b^q)) := by
    have e:=(zc47_unit hq ne)
    unfold zc47 at e
    rw [sub_eq_add_neg,CharTwo.neg_eq,←add_pow_char _ _ 2,pow_two] at e
    exact isUnit_of_mul_isUnit_left e
  have c:IsCoprime v.t (C (a^q)+C (b^q)) := by
    obtain ⟨x,hx⟩:=isUnit_iff_exists_inv.mp h
    exact ⟨0,x,by rw [zero_mul,zero_add,mul_comm,hx]⟩
  have e:u.det47 a b=(C (a^q)+C (b^q))*v.V+v.t*(w.P a*p.r b+w.P b*p.r a) := by
    unfold det47 denom
    change _+((C (a^q)+C (b^q))*v.V)=_
    ring
  rw [e]
  exact (c.mul_right v.cop).add_mul_left_right _
theorem joint_charge47 (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t) :
    v.t^3∣w.M2 a₀ ∧ v.t∣w.M1 a₀ ∧ ∃A B:K[X],f.a a₀=v.t^4*A ∧ f.H*f.b a₀=v.t^2*B ∧
      v.t∣v.t.derivative*A ∧ v.t∣v.t.derivative*B ∧ v.t∣v.t.derivative*f.c a₀ := by
  let d:=x.d a₀ (u.good a₀ h₀).mem
  obtain ⟨A,pa⟩ : v.t^4∣f.a a₀ := by rw [j.ea _ (u.good a₀ h₀).mem];exact dvd_mul_of_dvd_right v.at4 _
  obtain ⟨B,pb⟩ : v.t^2∣f.H*f.b a₀ := by
    rw [p.br _ (u.good a₀ h₀).mem]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (g_dvd v) _) _) _
  have l : 7≤ u.V.card:=le_trans (by decide) u.size
  let e : Fin 7 ↪ ↥u.V := (Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
  let z:=fun l:Fin 7=>(e l).val
  let m:=fun l:Fin 7=>u.shift47 a₀ (z l)
  let n:=fun l:Fin 7=>p.r (z l)
  have cop (i l:Fin 7) (h:i≠l) : IsCoprime (v.t^5) (m l*n i-m i*n l) := by
    exact (u.joint_comp47 a₀ hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
  have ok (i:Fin 7) := T47.divis d.D v.t A B m n i
    ((x.a a₀ (u.good a₀ h₀).mem).symm.trans pa) ((x.b a₀ (u.good a₀ h₀).mem).symm.trans pb)
    ((x.cform p a₀ (u.good a₀ h₀).mem _ _).symm.trans (u.shift_contact47 x h₀ (e i).property))
  have sols:=T47.solve m n _ _ cop ok
  have one (R:K[X]) (h:v.t^5∣v.t^4*R) : v.t∣R :=
    (mul_dvd_mul_iff_left (pow_ne_zero 4 v.tn)).mp (by rwa [←pow_succ])
  refine ⟨?_,?_,A,B,pa,pb,one _ (sols 5),one _ (sols 3),?_⟩
  · rw [x.m2 a₀ (u.good a₀ h₀).mem]
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp (by rw [←pow_add];exact sols 4)
  · rw [x.m1 a₀ (u.good a₀ h₀).mem]
    exact one _ (sols 2)
  · rw [x.c a₀ (u.good a₀ h₀).mem]
    exact one _ (sols 1)

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable {U:Finset K}
theorem joint_param47 (hq:q=1∨q=2) (win:ResidualWindow g) (a b:ℕ) (T:Finset K) :
    Span47.Param47 T 82 (fun z=>((g.F.coeff a).coeff b).map (evalRingHom z)) := by
  intro k
  refine ⟨((g.F.coeff a).coeff b).coeff k,?_,?_⟩
  · by_cases zero : ((g.F.coeff a).coeff b).coeff k=0
    · simp [zero]
    have h:=(mixed_le_iff q (41*q) g.F).mp win.height a b k zero
    rcases hq with rfl|rfl <;> omega
  · intro z hz
    rw [Polynomial.coeff_map]
    rfl

theorem joint_special47 {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A) (j:Fin 3) :
    d.D.gj j=((g.F.coeff 1).coeff (2*j.val)).map (evalRingHom z) ∧
    Mi d.D j=((g.F.coeff 0).coeff (2*j.val)).map (evalRingHom z) := by
  constructor
  · have eq : d.D.f1=(evalZContact g.F z).coeff 1 := by rw [←d.contact]; unfold KerD45Data.f1; rfl
    rw [←d.D.f1_coeff_even,eq]
    simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  · have eq : d.D.f0=(evalZContact g.F z).coeff 0 := by rw [←d.contact]; unfold KerD45Data.f0; rfl
    rw [Mi,←d.D.f0_coeff_even,eq]
    simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

theorem joint_cn47 (hq:q=1∨q=2) (win:ResidualWindow g) (a b:ℕ)
    (sz:1000≤ U.card) (z:K) {M:K[X]}
    (d:∀y∈U,M∣((g.F.coeff a).coeff b).map (evalRingHom y)) :
    M∣((g.F.coeff a).coeff b).map (evalRingHom z) := by
  have E:=(joint_param47 hq win a b (insert z U)).interpolate (Finset.subset_insert z U) (by omega) z (Finset.mem_insert_self _ _)
  rw [E]
  exact Finset.dvd_sum fun y hy=>dvd_mul_of_dvd_right (d y hy) _
end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

open Fibre47
theorem joint_force47 {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A)
    (i:I) (hk:g.k i=1) {t:K[X]} (et:t.eval (BinaryIRSProfile.domain i)=0)
    (a:t^2∣d.D.gj 2) (b:t^2∣d.D.gj 1)
    (m2:t∣Mi d.D 2) (m1:t∣Mi d.D 1) (T:Finset K) (sz:6≤ T.card) : i∈A := by
  let c:=BinaryIRSProfile.domain i
  have vanish (F:K[X]) (h:t^2∣F) : F.eval c=0 ∧ F.derivative.eval c=0:=by
    obtain ⟨R,rfl⟩:=h
    rw [derivative_mul,derivative_square]
    simp [c,et]
  have mm (F:K[X]) (h:t∣F) : F.eval c=0:=by
    obtain ⟨R,rfl⟩:=h
    rw [eval_mul,et,zero_mul]
  have hit:=receiver d.D i (by rw [d.orders,hk])
  have cz:(d.D.gj 0).eval c=0:=by
    have e:(liftH d.D (C (d.D.y i)) 1).eval c=0:=by rw [hOne,evalbi,eval_C];exact hit.2
    simpa [liftH,eval_mul,eval_add,eval_pow,(vanish _ a).1,(vanish _ b).1] using e

  have s (W:K[X]) : (liftC d.D W 1).eval c=(Mi d.D 0).eval c+(d.D.gj 0).derivative.eval c*W.eval c:=by
    simp only [liftC,liftH,liftF,eval_add,eval_mul,eval_pow,eval_one,
      (vanish _ a).1,(vanish _ b).1,(vanish _ a).2,(vanish _ b).2,mm _ m1,mm _ m2,cz]
    ring
  have r:(liftC d.D (C (d.D.y i)) 1).eval c=0 :=
    (characterize d.D i _).mp hit _ eval_C
  have actual:(liftC d.D d.D.P 1).eval c=0:=by
    have e:liftC d.D d.D.P 1=0:=by
      have hv : evalContact d.D.F d.D.P = 0 := by
        unfold KerD45Data.F
        exact d.D.hFvan
      rw [N47.shape47 d] at hv
      simp only [evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
      rw [cOne];simpa [mul_comm] using hv
    rw [e,eval_zero]
  rw [s,eval_C] at r
  rw [s] at actual
  have nz:(d.D.gj 0).derivative.eval c≠0:=by
    intro eq
    obtain ⟨W,hw⟩:=witness d i T sz
    apply hw
    rw [s,eq,zero_mul,add_zero]
    simpa [eq] using r
  rw [←d.fitSet,d.fullFits]
  apply mul_left_cancel₀ nz
  exact add_left_cancel (actual.trans r.symm)

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}


namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

theorem tjoint47 (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
    (all:∀y∈U,u.Admit B g y) (sz:1000≤ U.card)
    (i:I) (hk:g.k i=1) (t:v.t.eval (BinaryIRSProfile.domain i)=0) :
    i∈Tangent47.Joint47 g := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,?_⟩
  intro z V A d
  have special (y:K) (hy:y∈U) :
      v.t^2∣((g.F.coeff 1).coeff (2*(2:Fin 3).val)).map (evalRingHom y) ∧
      v.t^2∣((g.F.coeff 1).coeff (2*(1:Fin 3).val)).map (evalRingHom y) ∧
      v.t∣((g.F.coeff 0).coeff (2*(2:Fin 3).val)).map (evalRingHom y) ∧
      v.t∣((g.F.coeff 0).coeff (2*(1:Fin 3).val)).map (evalRingHom y) := by
    have mem:=(u.good y (all y hy).mem).mem
    let d:=x.d y mem
    obtain ⟨m2,m1,A₁,B₁,e₁,e₂,_⟩:=u.joint_charge47 x (all y hy).mem hq (all y hy).st
    rw [←(joint_special47 d 2).1,←(joint_special47 d 1).1,←(joint_special47 d 2).2,←(joint_special47 d 1).2,
      ←x.a y mem,←x.b y mem,←x.m2 y mem,←x.m1 y mem]

    exact ⟨(pow_dvd_pow _ (by decide : 2≤4)).trans ⟨A₁,e₁⟩,⟨B₁,e₂⟩,
      (dvd_pow_self _ (by decide : 3≠0)).trans m2,m1⟩
  apply joint_force47 d i hk t _ _ _ _ U (by omega)
  · rw [(joint_special47 d 2).1]
    exact joint_cn47 hq win _ _ sz z (fun y hy=>(special y hy).1)
  · rw [(joint_special47 d 1).1]
    exact joint_cn47 hq win _ _ sz z (fun y hy=>(special y hy).2.1)
  · rw [(joint_special47 d 2).2]
    exact joint_cn47 hq win _ _ sz z (fun y hy=>(special y hy).2.2.1)
  · rw [(joint_special47 d 1).2]
    exact joint_cn47 hq win _ _ sz z (fun y hy=>(special y hy).2.2.2)

end Equiv

end LinearJet.Pencil.Reduced
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree B6407MixedGradedShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I R B : Type*} [Fintype I] [Fintype R] [Fintype B]

section
/-- Total-degree columns with variable primary contact and missed-site depths. -/
theorem interpolate47 {A : Type*} [Fintype A] {w W WF s q T H J JB : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (orders primaryOrder : I→ℕ) (reg : R→ I) (bad : B→ I) (regularDepth : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (total : totalDegree F=5)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→ Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (extra : Global K w W s q T →ₗ[K] (A→ K))
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+Fintype.card A+
        Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
      Fintype.card (TotalSlots w W s q T J)+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H),
      resultant F (source q T u) 1 s≠0 ∧ totalDegree (source q T u)≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) ∧ extra u=0 := by
  classical
  let U := TotalSlots w W s q T J→ K
  let V := Aux K primaryOrder orders s 1 q T H
  let C := ExceptionalColumns B s JB T H exceptionalDepth db→ K
  let bx := x ∘ bad
  let byv := y ∘ bad
  let bf (r : B) := localized (bx r) (byv r) fc
  let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((B6407TotalDegree.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let sourceRead := (B6407TotalDegree.extend w W s q T J).comp
    ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
  let primaryRows := (primary primaryOrder orders x y fc).comp
    (L₁.comp (LinearMap.fst K (U×V) C))
  let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
  let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
    LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
  let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
    (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
      (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
  let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
    LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
  let rows := primaryRows.prod (regularRows.prod (BRows.prod (extra.comp sourceRead)))
  have bz (uvz : (U×V)×C) (h : BRows uvz=0) (i : B) : btests i uvz=0 := by
    funext j t
    exact congrFun h ⟨i,j,t⟩
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0< w := by omega
  have hfc := heq ▸ height
  have hf r j : Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
    shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
  have unique : ∀ u,rows u=0 → out u=0 → u=0 := by
    rintro ⟨⟨u,v⟩,z⟩ eq eu
    have p : primary primaryOrder orders x y fc (B6407TotalDegree.extend w W s q T J u,v)=0 :=
      congrArg Prod.fst eq
    change u=0 at eu
    have uu : B6407TotalDegree.extend w W s q T J u=0 := by rw [eu,map_zero]
    have vz : v=0 := zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
      (B6407TotalDegree.extend w W s q T J u,v) p uu
    have ez : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2.1) eq
    have zz : z=0 := by
      funext ⟨i,j,t⟩
      let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
      have e : sourceRead ((u,v),z)=0 := uu
      have et := bz ((u,v),z) ez i
      change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
        (sourceRead ((u,v),z),zread i z)=0 at et
      rw [e] at et
      have hG (j : ℕ) : Bounds ((g 0).coeff j) (s+3*j) JB T := by
        simp only [map_zero,coeff_zero]
        exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
      have h := B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
        hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
      exact congrFun (congrFun h j) t
    simp [eu,vz,zz]
  have sz :
      Module.finrank K (Rows K primaryOrder s q T ×
        (((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×((ExceptionalRows B s JB T H exceptionalDepth→ K)×(A→ K))))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
          (J-5)→ K) < Module.finrank K ((U×V)×C) := by
    simp only [Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.card_univ,nsmul_eq_mul]
    simpa only [Nat.add_assoc,Nat.cast_id] using surplus
  have sz' : Module.finrank K (Rows K primaryOrder s q T ×
        (((r : R)→ B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)→ K)×((ExceptionalRows B s JB T H exceptionalDepth→ K)×(A→ K))))+
        Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
          (J-totalDegree F)→ K) < Module.finrank K ((U×V)×C) := by
    rw [slope,total]
    exact sz
  obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩ := exists_outside_multiples rows out
    (totalMultiples F w W s q T J) unique sz'
  let U' := B6407TotalDegree.extend w W s q T J u
  have hp : primary primaryOrder orders x y fc (U',v)=0 := congrArg Prod.fst zero
  have proper := proper_total F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
  refine ⟨U',v,slope ▸ proper,total_source hw0 u,?_,?_,?_,?_⟩
  · exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
  · have er : regularRows ((u,v),z)=0 := congrArg (fun p => p.2.1) zero
    intro i l hl j lo hi
    have eo : B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0 :=
      congrFun er i
    exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
      (hy (reg i)) height U' eo l j hl lo hi
  · have eb : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2.1) zero
    intro i
    have e := bz ((u,v),z) eb i
    let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
    change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
    have gr j : Bounds ((g U').coeff j) (s+3*j) JB T :=
      (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl hJB le_rfl
    exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
      hH (hd i) (hf i) (ha i) (hL i) gr e

  · exact congrArg (fun p => p.2.2.2) zero
end
end ProximityPrize.SubmissionBinaryLower.B6407MixedTotal
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
section
noncomputable section

theorem shear_sum (P : BiPoly K) (z : K) (i b : ℕ) :
    ((P.comp (X+C (C z*X))).coeff b).coeff i =
      ∑ j∈Finset.range (i+1), (j+b).choose b * (P.coeff (j+b)).coeff (i-j)*z^j := by
  let D:=(hasseDeriv b P).natDegree
  rw [←taylor_apply,taylor_coeff,eval_eq_sum_range' (n:=D+(i+1)) (by unfold D;omega),
    Polynomial.finsetSum_coeff]
  have sub : Finset.range (i+1) ⊆ Finset.range (D+(i+1)) :=
    Finset.range_mono (by omega)
  refine Eq.trans (Finset.sum_subset sub ?_).symm ?_
  · intro j _ hj
    have le : ¬ j ≤ i := by rw [Finset.mem_range] at hj;omega
    rw [mul_pow,←mul_assoc,coeff_mul_X_pow',ite_eq_right le]
  · apply Finset.sum_congr rfl
    intro j hj
    have le : j ≤ i := by rw [Finset.mem_range] at hj;omega
    rw [mul_pow,←mul_assoc,coeff_mul_X_pow',ite_eq_left le,hasseDeriv_coeff,
      ← map_pow, ← map_natCast (C : K→+*K[X]),mul_comm _ (C (z^j)),coeff_C_mul,coeff_C_mul]
    ring

def powerShear (A B : K[X]) (P : BiPoly (Polynomial K)) (i b : ℕ) : K[X] :=
  ∑ j∈Finset.range (i+1), (j+b).choose b * (P.coeff (j+b)).coeff (i-j)*A^j*B^(i-j)

theorem powerShear_eval (A B : K[X]) (P : BiPoly (Polynomial K)) (i b : ℕ) (z : K)
    (hn:B.eval z≠0) (clr:powerShear A B P i b = 0) :
    ((((P.map (mapRingHom (evalRingHom z))).comp
        (X+C (C (A.eval z/B.eval z)*X))).coeff b).coeff i)=0 := by
  apply mul_right_cancel₀ (pow_ne_zero i hn)
  rw [zero_mul,shear_sum,Finset.sum_mul,← eval_zero (x:=z),←clr]
  unfold powerShear
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j ≤ i := by rw [Finset.mem_range] at hj;omega
  rw [coeff_map,coe_mapRingHom,coeff_map,coe_evalRingHom,div_pow,mul_assoc,
    show B.eval z^i=B.eval z^j*B.eval z^(i-j) from by rw [←pow_add,Nat.add_sub_of_le le],
    ←mul_assoc (A.eval z^j / B.eval z^j),div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  simp only [eval_mul,eval_pow,eval_natCast]
  ring

end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end
