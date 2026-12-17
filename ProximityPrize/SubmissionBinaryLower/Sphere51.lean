import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticCap47
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open scoped Classical BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5100
open Quintic47 (dot Pos spread dot_pos square)

namespace Sphere51
noncomputable section

variable {I J:Type*} (S:Finset I) (Q:Finset J)

def poly (s a b x:ℝ):ℝ:=(x-s)*(x^2+a*x+b)^2

def c4 (s a:ℝ):ℝ:=2*a-s
def c3 (s a b p:ℝ):ℝ:=a^2+2*b-2*a*s+p
def c2 (s a b p:ℝ):ℝ:=2*a*b-s*(a^2+2*b)+p*c4 s a
def c1 (s a b p:ℝ):ℝ:=b^2-2*a*b*s+p*c3 s a b p
def cap (M a b:ℝ):ℝ:=M*(M^2+a*M+b)^2

def level (B:ℕ) (D s M a b p:ℝ):Prop:=
  0<D∧0≤ s∧0≤M∧0≤a∧0≤b∧2097154*p≤3*D^2∧
  0≤c4 s a∧0≤c3 s a b p∧0≤c2 s a b p∧0≤c1 s a b p∧
  2097152*cap M a b<(B:ℝ)*(c2 s a b p*D^2-2097152*s*b^2)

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
        · subst j
          have n:0≤dot Q f i i:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
          have h:=diag i hi
          refine mul_le_mul ((sub_le_self _ sn).trans h) ?_ (sq_nonneg _) mn
          exact pow_le_pow_left₀ (by positivity) (add_le_add_left
            (add_le_add (pow_le_pow_left₀ n h _) (mul_le_mul_of_nonneg_left h an)) _) _
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair i hi j hj e)) (sq_nonneg _)
      _=cap M a b:=by simp [hi]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum each

theorem cubic (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    {D p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:2097154*p≤3*D^2):
    Pos S (fun i j=>dot Q f i j^3-p*dot Q f i j):=by
  intro w
  have ha:=spread S Q f T sub count D diag w
  have hb:=dot_pos S Q f w
  have h:=mul_nonneg (sub_nonneg.mpr hp) hb
  have e:(∑i∈S,∑j∈S,w i*w j*(2097154*dot Q f i j^3-3*D^2*dot Q f i j))+
        (3*D^2-2097154*p)*(∑i∈S,∑j∈S,w i*w j*dot Q f i j)=
        2097154*(∑i∈S,∑j∈S,w i*w j*(dot Q f i j^3-p*dot Q f i j)):=by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  linarith only [ha,h,e]

theorem lower (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    {D s a b p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:2097154*p≤3*D^2)
    (h4:0≤c4 s a) (h3:0≤c3 s a b p) (h2:0≤c2 s a b p) (h1:0≤c1 s a b p):
    (S.card:ℝ)^2*(c2 s a b p*D^2-2097152*s*b^2)≤
      2097152*(∑i∈S,∑j∈S,poly s a b (dot Q f i j)):=by
  let K (i j:I):=dot Q f i j^3-p*dot Q f i j
  have hk:Pos S K:=cubic S Q f T sub count diag hp
  have m5:=((hk.times S Q f).times S Q f) (fun _=>1)
  have m4:=(hk.times S Q f) (fun _=>1)
  have m3:=hk (fun _=>1)
  have m1:=dot_pos S Q f (fun _=>1)
  simp only [one_mul] at m5 m4 m3 m1
  have eq (i j:I):poly s a b (dot Q f i j)=
      K i j*dot Q f i j*dot Q f i j+c4 s a*(K i j*dot Q f i j)+
        c3 s a b p*K i j+c2 s a b p*(dot Q f i j)^2+c1 s a b p*dot Q f i j-s*b^2:=by
    unfold K poly c1 c2 c3 c4
    ring
  have h:=mul_le_mul_of_nonneg_left (square S Q f T sub count D diag) h2
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul]
  linarith only [m5,mul_nonneg h4 m4,mul_nonneg h3 m3,mul_nonneg h1 m1,h]

theorem size (f:I→J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    {D s M a b p:ℝ} {B:ℕ} (hl:level B D s M a b p)
    (diag:∀i∈S,dot T f i i=D) (top:∀i∈S,dot Q f i i≤M)
    (pair:∀i∈S,∀j∈S,i≠j→dot Q f i j≤ s):S.card≤B:=by
  obtain ⟨_,sn,mn,an,bn,hp,h4,h3,h2,h1,hc⟩:=hl
  have hu:=upper S Q f sn mn an bn top pair
  have hd:=lower S Q f T sub count diag hp h4 h3 h2 h1
  have cn:0≤cap M a b:=mul_nonneg mn (sq_nonneg _)
  have gain:0≤c2 s a b p*D^2-2097152*s*b^2:=by
    by_contra! h
    have hc':=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) B) h.le
    linarith only [hc,hc',cn]
  by_contra! fail
  have bl:(B:ℝ)≤S.card:=by exact_mod_cast fail.le
  have z:0<(S.card:ℝ):=by exact_mod_cast (show 0<S.card by omega)
  have c:=mul_lt_mul_of_pos_left (hc.trans_le (mul_le_mul_of_nonneg_right bl gain)) z
  linarith only [hd,hu,c]

/- Rescaling follows Light47.scale in gunjoh001’s PR844, with variable upper diagonal. -/
theorem scale (f:I→ J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D s M:ℤ) (B:ℕ) {a b p:ℝ} (hl:level B ((D:ℝ)/10000000000) ((s:ℝ)/10000000000) ((M:ℝ)/10000000000) a b p)
    (diag:∀i∈S,D≤ Sphere47.gram T f i i)
    (top:∀i∈S,Sphere47.gram Q f i i≤M)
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
        ((mul_le_of_le_one_left (nonneg j) (le i hi)).trans (le j hj)))
  apply size S Q p T sub count hl
  · intro i hi
    have d:0<(D:ℝ):=by linarith only [hl.1]
    have t:=pos i hi
    rw [eq,←sq]
    unfold c
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ t.ne']
  · intro i hi
    rw [eq]
    apply scaled _ _ _ _ hi hi hl.2.2.1
    rw [div_mul_cancel₀ _ (by norm_num : (10000000000:ℝ)≠0)]
    exact_mod_cast top i hi
  · intro i hi j hj ne
    rw [eq]
    apply scaled _ _ _ _ hi hj hl.2.1
    rw [div_mul_cancel₀ _ (by norm_num : (10000000000:ℝ)≠0)]
    exact_mod_cast pair i hi j hj ne

theorem bound342 (f:I→J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (diag:∀i∈S,4342500000000000≤Sphere47.gram T f i i)
    (top:∀i∈S,Sphere47.gram Q f i i≤4940000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→Sphere47.gram Q f i j≤3420000000000):
    S.card≤951000000000000:=by
  apply scale S Q f T sub count _ _ _ _ (a:=2274) (b:=507990) (p:=269755) _ diag top pair
  norm_num [level,c1,c2,c3,c4,cap]

end
end Sphere51
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
