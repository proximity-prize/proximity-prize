import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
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

section
namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)

def fee (b c:J) (x:ℝ) : ℝ := x^2+2*(if b=c then 0 else x^2)

theorem fee_nonneg (b c:J) (x:ℝ) : 0≤ fee b c x := by
  unfold fee
  split_ifs <;> positivity

theorem row (b:J) (z:J→ℝ) (T:Finset J) (count:T.card≤2097152) :
    3*(∑c∈T,z c)^2 ≤ 2097154*∑c∈T,fee b c (z c) := by
  let ys:=∑c∈T,z c
  have eq (c:J) :
      6*2097154*ys*z c ≤ 2097154^2*fee b c (z c)+3*ys^2+
      (if b=c then 6*ys^2 else 0) := by
    unfold fee
    split_ifs
    · linarith only [sq_nonneg (2097154*z c-3*ys)]
    · linarith only [sq_nonneg (2097154*z c-ys)]
  have sum:=Finset.sum_le_sum (s:=T) fun c _=> eq c
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_ite_eq] at sum
  have ct : (T.card:ℝ)≤2097152:=by exact_mod_cast count
  have extra : (if b∈T then 6*ys^2 else 0)≤6*ys^2 := by split_ifs <;> first | exact le_rfl | positivity
  unfold ys at *
  linarith only [sum,extra,mul_le_mul_of_nonneg_right ct (sq_nonneg (∑c∈T,z c))]

theorem triples (F:J→ J→ J→ℝ) (ab:∀b c d,F b c d=F c b d)
    (ac:∀b c d,F b c d=F d c b) :
    (∑b∈Q,∑c∈Q,fee b c (F b c c)) ≤ ∑b∈Q,∑c∈Q,∑d∈Q,F b c d^2 := by
  let zs (b c:J):= if b=c then 0 else F b c c^2
  have eq (b c:J) (hb:b∈Q) (hc:c∈Q) :
      zs b c + zs c b + (if b=c then ∑d∈Q,F d b b^2 else 0) ≤ ∑d∈Q,F b c d^2 := by
    by_cases h:b=c
    · subst c
      simp only [zs,if_true,zero_add]
      exact le_of_eq (Finset.sum_congr rfl fun d _=>by rw [ac])
    · have h' : c≠b:=Ne.symm h
      have hh := Finset.sum_le_sum (s:=Q) (f:=fun d=> (if c=d then F b c c^2 else 0)+
        (if b=d then F c b b^2 else 0)) (g:=fun d=> F b c d^2) (by
          intro d hd
          by_cases h1:c=d
          · subst d
            simp [h]
          by_cases h2:b=d
          · subst d
            simp only [if_neg h',if_true,zero_add]
            rw [ab c b b]
          simp only [if_neg h1,if_neg h2,zero_add]
          exact sq_nonneg _)
      simpa only [zs,if_neg h,if_neg h',add_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,
        if_pos hb,if_pos hc] using hh
  have hh (b:J) (hb:b∈Q) :
      (∑c∈Q,zs b c)+(∑c∈Q,zs c b)+(∑d∈Q,F d b b^2) ≤ ∑c∈Q,∑d∈Q,F b c d^2 := by
    simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hb] using
      Finset.sum_le_sum (s:=Q) (eq b · hb ·)
  have both:=Finset.sum_le_sum hh
  simp only [Finset.sum_add_distrib] at both
  rw [Finset.sum_comm (f:=fun b c=>zs c b),Finset.sum_comm (f:=fun b d=>F d b b^2)] at both
  simp only [fee,Finset.sum_add_distrib,←Finset.mul_sum]
  unfold zs at both
  linarith only [both]

end
end Quintic47
end
section
namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)

theorem spread (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D:ℝ) (diag:∀i∈S,dot T f i i=D) :
    Pos S (fun i j=>2097154*dot Q f i j^3-3*D^2*dot Q f i j) := by
  intro w
  simp only [mul_sub,mul_left_comm (w _ *w _) (2097154:ℝ),mul_left_comm (w _ *w _) (3*D^2),
    Finset.sum_sub_distrib,←Finset.mul_sum,cube_form,form]
  let F (b c d:J) := ∑i∈S,w i*(f i b*f i c*f i d)
  have ab (b c d:J) : F b c d=F c b d := Finset.sum_congr rfl fun i _=> by ring
  have ac (b c d:J) : F b c d=F d c b := Finset.sum_congr rfl fun i _=> by ring
  have tt (b:J) : ∑c∈T,F b c c=D*(∑i∈S,w i*f i b) := by
    unfold F
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi=>?_
    rw [←diag i hi]
    unfold dot
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _=>by ring
  have row_bound (b:J) : 3*D^2*(∑i∈S,w i*f i b)^2 ≤ 2097154*∑c∈Q,fee b c (F b c c) := by
    rw [mul_assoc,←mul_pow,←tt]
    apply (row b (fun c=>F b c c) T count).trans
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>fee_nonneg _ _ _) (by norm_num)
  have both:=Finset.sum_le_sum (s:=Q) fun b _=>row_bound b
  simp only [←Finset.mul_sum] at both
  exact sub_nonneg.mpr (both.trans (mul_le_mul_of_nonneg_left (triples Q F ab ac) (by norm_num)))

end
end Quintic47
end
section
namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)

theorem square (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D:ℝ) (diag:∀i∈S,dot T f i i=D) :
    (S.card:ℝ)^2*D^2 ≤ 2097152*(∑i∈S,∑j∈S,dot Q f i j^2) := by
  let h (i:I) (p:J×J) := f i p.1*f i p.2
  have eq (i j:I) : (1:ℝ)*1*dot (Q×ˢQ) h i j=dot Q f i j^2 := by
    rw [one_mul,one_mul,pow_two]
    unfold dot
    rw [Finset.sum_product,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _=>?_
    simp only [h]
    ring
  have hh:=form S (Q×ˢQ) h (fun _=>1)
  simp only [eq] at hh
  simp only [one_mul,Finset.sum_product,h] at hh
  let d (a:J):=∑i∈S,f i a*f i a
  have dd : (S.card:ℝ)*D=∑a∈T,d a := by
    unfold d
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,nsmul_eq_mul,dot] using
      Finset.sum_congr (s₁:=S) rfl (fun i hi=>(diag i hi).symm)
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=> (1:ℝ)) d
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  rw [←mul_pow,dd,hh]
  refine cs.trans (mul_le_mul (by exact_mod_cast count) ?_ (by positivity) (by norm_num))
  calc
    _ ≤ ∑a∈Q,d a^2 := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>sq_nonneg _
    _ ≤ _ := Finset.sum_le_sum fun a ha=>Finset.single_le_sum (f:=fun b=>(∑i∈S,f i a*f i b)^2)
      (fun _ _=>sq_nonneg _) ha

end
end Quintic47
end
section
namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)

def phi (s x:ℝ):=x^2*(x-s)*(x+s)^2

theorem upper (s:ℝ) (sn:0≤ s) (sl:s≤600)
    (diag:∀i∈S,dot Q f i i≤725000)
    (pair:∀i∈S,∀j∈S,i≠j→ dot Q f i j≤ s) :
    (∑i∈S,∑j∈S,phi s (dot Q f i j)) ≤ (S.card:ℝ)*(725000^3*725600^2) := by
  have hp (i:I) (hi:i∈S) : (∑j∈S,phi s (dot Q f i j))≤725000^3*725600^2 := by
    calc
      _ ≤ ∑j∈S,if i=j then (725000:ℝ)^3*725600^2 else 0 := by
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
end Quintic47
end
section
namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)

def level (B:ℕ) (D s:ℝ) : Prop :=
  0< D ∧ 0≤ s ∧ s≤600 ∧ 0≤3*D^2-2097154*s^2 ∧
  2097152*2097154*(725000^3*725600^2) <
    (3*D^2-2097154*s^2)*s*D^2*B

theorem size (f:I→ J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D s:ℝ) (B:ℕ) (hl:level B D s)
    (diag:∀i∈S,dot T f i i=D)
    (top:∀i∈S,dot Q f i i≤725000)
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
    (top:∀i∈S,Sphere47.gram Q f i i≤7250000000000000)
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
end Quintic47
end
section
namespace Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)

private theorem num (D s u b k:ℝ) (B:ℕ)
    (du:D=435500-0.5*u) (su:s=b-0.0007*u) (n:0≤ u) (l:u≤57222)
    (lo:380≤ b) (hi:b≤530)
    (cn:0≤ k) (c0:k≤3*435500^2-2097154*b^2)
    (c1:k≤3*(435500-0.5*57222)^2-2097154*(b-0.0007*57222)^2)
    (big:2097152*2097154*(725000^3*725600^2)< k*(b-41)*406000^2*(B:ℝ)) :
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
  (s=516 ∧ 1600000000000000000≤ B) ∨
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
  · have c : (1600000000000000000:ℝ)≤(B:ℝ):=by exact_mod_cast z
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
    (top:∀i∈S,Sphere47.gram Q f i i≤7250000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q f i j≤ s*10000000000-7000000*u) :
    S.card≤ B := by
  exact scale S Q f T sub count _ _ _ (level_num u s B n l tier) diag top pair

theorem high (f:I→ J→ℤ)
    (top:∀i∈S,Sphere47.gram Q f i i≤7250000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q f i j≤-1000000000000) :
    S.card≤7251 := by
  let G:=Sphere47.gram Q f
  have pos : 0≤∑i∈S,∑j∈S,G i j := by
    calc
      _ ≤ ∑k∈Q,(∑i∈S,f i k)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
      _ = _ := by
        unfold G Sphere47.gram
        simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm
  have ub (i:I) (hi:i∈S) :
      (∑j∈S,G i j)≤7251000000000000-(S.card:ℤ)*1000000000000 := by
    calc
      _ ≤ ∑j∈S,((if i=j then 7251000000000000 else 0)-1000000000000 :ℤ) := by
        refine Finset.sum_le_sum fun j hj=>?_
        split_ifs with h
        · subst j
          exact top i hi
        · exact pair i hi j hj h
      _ = _ := by simp [Finset.sum_sub_distrib,hi]
  have h:=pos.trans (Finset.sum_le_sum ub)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  by_contra fail
  exact not_lt.mpr h (mul_neg_of_pos_of_neg (by omega) (by omega))

end
end Quintic47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
