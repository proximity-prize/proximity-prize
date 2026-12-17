import ProximityPrize.SubmissionLower.Promote86

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/


/-! Promotion costs, indexed by surplus t, slack g and second-jet
exponent f. The f ≤ g constraint makes the per-slice charge cubic. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6986.Promote
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open Koala6984 Koala6984.Shift Finset
noncomputable section

abbrev Bin (v e:ℕ) := Σ t:Fin v, Σ g:Fin (v-t.val),
  Fin (g.val+e+1) × Fin (v-t.val - g.val)

def adjustment (u c:ℕ) := (u*(u+1)*(u+2)*(u+4*c-1))/12
def rebate (v e J:ℕ) :=
  let half:=(J+1)/2
  adjustment (v-(half-e)) (e-half)

def fee (a:Shape) (T q z:ℕ) :=
  let e:=a.j-q
  let v:=delta a.j T q-e
  (v*(v+1)*(v+2)*(v+3)+4*e*v*(v+1)*(v+2))/24 - rebate v e a.j

private theorem pieces (d:ℕ) :
    6*(∑ g ∈ range d, (g+1)*(d-g)) = d*(d+1)*(d+2) := by
  have two (n:ℕ) : 2*(∑ g ∈ range n, (g+1)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have h : (∑ g ∈ range d, (g+1)*(d+1-g)) =
        ∑ g ∈ range d, ((g+1)*(d-g)+(g+1)) :=
      sum_congr rfl fun g hg => by
        have := mem_range.mp hg
        rw [show d+1-g=d-g+1 by omega,mul_add,mul_one]
    rw [h,sum_add_distrib, show d+1-d=1 by omega]
    nlinarith [two d]

private theorem cap (v e:ℕ) : Fintype.card (Bin v e) ≤
    (v*(v+1)*(v+2)*(v+3)+4*e*v*(v+1)*(v+2))/24 := by
  have hcard : Fintype.card (Bin v e) =
      ∑ t ∈ range v, ∑ g ∈ range (v-t), (g+e+1)*(v-t-g) := by
    simp only [Bin,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range (fun g => (g+e+1)*(v-t.val-g)) _
  have sum2 (d:ℕ) : 2*(∑ g ∈ range d, (d-g))=d*(d+1):=by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero]
      nlinarith
  have av (d:ℕ):6*(∑ g ∈ range d, (g+e+1)*(d-g))=
      d*(d+1)*(d+2)+3*e*d*(d+1):=by
    simp_rw [show ∀ g:ℕ,(g+e+1)*(d-g)=(g+1)*(d-g)+e*(d-g) from fun g=>by ring]
    rw [sum_add_distrib,←mul_sum,mul_add,pieces]
    rw [show 6*(e*(∑ g ∈ range d,(d-g)))=3*e*(2*(∑ g ∈ range d,(d-g))) by ring,sum2]
    ring
  rw [hcard,Nat.le_div_iff_mul_le (by decide)]
  clear hcard
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,Nat.sub_zero] at ih ⊢
    rw [add_mul]
    nlinarith only [ih,av (v+1)]

variable {a:Shape} {T q z:ℕ}

private theorem lower (y:More a T q z) :
    0 ≤ q ∧ z=0 ∧ weight (exponent a q y.1.2)+count a T q ≤ y.1.1.val ∧
    surplus T y.1 < delta a.j T q ∧
    y.2.val < delta a.j T q - surplus T y.1 - (a.j-(y.1.2.1.val+y.1.2.2.val)) := by
  have h:=y.2.isLt
  unfold Req at h
  split at h
  · rename_i h'
    refine ⟨Nat.zero_le _,h'.1,h'.2,?_,h⟩
    omega
  · omega

private theorem bounds (y:More a T q z) : 2*y.1.2.1.val+y.1.2.2.val ≤ a.j := by
  have hf:= y.1.2.1.isLt
  have hj:= y.1.2.2.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at hf hj
  omega

private theorem min_cap (y:More a T q z) :
    a.j-q ≤ a.j-(y.1.2.1.val+y.1.2.2.val):=by
  have hf:= y.1.2.1.isLt
  have hj:= y.1.2.2.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at hf hj
  omega

private def send (y:More a T q z) : Bin (delta a.j T q-(a.j-q)) (a.j-q) :=
  ⟨⟨surplus T y.1,by
      have:=min_cap y
      have:= (lower y).2.2.2.2
      omega⟩,
    ⟨a.j-(y.1.2.1.val+y.1.2.2.val)-(a.j-q),by
      simp only
      have := (lower y).2.2.2.2
      omega⟩,⟨y.1.2.1.val,by simp only;have:=bounds y;omega⟩,
    ⟨y.2.val,by simp only;have:= (lower y).2.2.2.2;omega⟩⟩

private theorem efin {i j:ℕ} (e:i=j) {x:Fin i} {y:Fin j} (h:x.val=y.val) : HEq x y := by
  subst j
  exact heq_of_eq (Fin.ext h)

private theorem one : Function.Injective (send (a:=a) (T:=T) (q:=q) (z:=z)) := by
  intro x y he
  have h₁ : surplus T x.1 = surplus T y.1 := congrArg (fun w => w.1.val) he
  have h₂ : a.j-(x.1.2.1.val+x.1.2.2.val)-(a.j-q) = a.j-(y.1.2.1.val+y.1.2.2.val)-(a.j-q) :=
    congrArg (fun w => w.2.1.val) he
  have h₃ : x.1.2.1.val = y.1.2.1.val := congrArg (fun w => w.2.2.1.val) he
  have h₄ : x.2.val = y.2.val := congrArg (fun w => w.2.2.2.val) he
  have hmx:=min_cap x
  have hmy:=min_cap y
  have hx:=bounds x
  have hy:=bounds y
  have hj : x.1.2.2.val = y.1.2.2.val := by omega
  have hf : x.1.2 = y.1.2 := by
    apply Sigma.ext (Fin.ext h₃)
    exact efin (by rw [h₃]) hj
  have hi : x.1.1.val = y.1.1.val := by
    have hp := (lower x).2.2.1
    have hq := (lower y).2.2.1
    unfold surplus at h₁
    rw [hf] at h₁ hp
    omega
  have hxy : x.1 = y.1 := Prod.ext (Fin.ext hi) hf
  apply Sigma.ext hxy
  exact efin (by rw [hxy]) h₄

/-- The second derivative exponent f is at most the deficit g+e.
It is also at most J−g−e. Exponents above the latter bound form a triangle
in every slice, providing the following exact correction. -/
private abbrev Spare (u c:ℕ) := Σ t:Fin u, Σ i:Fin (u-t.val),
  Fin (2*(i.val+c)) × Fin (u-t.val-i.val)

private theorem spareCard (u c:ℕ) : adjustment u c ≤ Fintype.card (Spare u c) := by
  have sum2 (d:ℕ):2*(∑ g ∈ range d, (d-g))=d*(d+1):=by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero] at ih ⊢
      nlinarith
  have one (d:ℕ) :
      3 * (∑ i∈range d,2*(i+c)*(d-i)) + d*(d+1) = d*(d+1)*(d+3*c) := by
    have eq1 : (∑ i∈range d,2*(i+c)*(d-i)) + 2*(∑ i∈range d,(d-i)) =
        2*(∑ i∈range d,(i+1)*(d-i))+2*c*(∑ i∈range d,(d-i)) := by
      simp only [mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun i _=>by ring
    nlinarith only [eq1,sum2 d,pieces d,congrArg (fun t:ℕ => c*t) (sum2 d)]
  have eq1 : Fintype.card (Spare u c) =
      ∑ t∈range u,∑ i∈range (u-t),2*(i+c)*(u-t-i):= by
    simp only [Spare,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range (fun i => 2*(i+c)*(u-t.val-i)) _
  rw [eq1]
  have formula (u:ℕ) : 12*(∑ t∈range u,∑ i∈range (u-t),2*(i+c)*(u-t-i)) +
      u*(u+1)*(u+2) = u*(u+1)*(u+2)*(u+4*c) := by
    induction u with
    | zero=>simp
    | succ u ih=>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero] at ih ⊢
      nlinarith only [ih,one (u+1)]
  unfold adjustment
  by_cases hu:u=0
  · simp [hu]
  have h : u*(u+1)*(u+2)*(u+4*c-1) =
      12*(∑ t∈range u,∑ i∈range (u-t),2*(i+c)*(u-t-i)):=by
    nlinarith only [formula u,
      congrArg (fun x:ℕ=>u*(u+1)*(u+2)*x) (show u+4*c-1+1=u+4*c by omega)]
  rw [h]
  omega

private abbrev Omitted (a:Shape) (T q:ℕ) :=
  Spare (delta a.j T q-(a.j-q)-((a.j+1)/2-(a.j-q))) (a.j-q-(a.j+1)/2)

private def spare (x:Omitted a T q) : Bin (delta a.j T q-(a.j-q)) (a.j-q) :=
  let e:=a.j-q
  let k:=(a.j+1)/2-e
  let g:=x.2.1.val+k
  ⟨⟨x.1.val,by have := x.1.isLt;omega⟩,
   ⟨g,by simp only [g,k,e]; have := x.2.1.isLt;omega⟩,
   ⟨a.j-(g+e)+1+x.2.2.1.val,by
     simp only [g,k,e]
     have h1:=x.2.1.isLt
     have h2:=x.2.2.1.isLt
     have h3:delta a.j T q≤a.j:=by unfold delta;omega
     omega⟩,⟨x.2.2.2.val,by simp only [g,k,e]; have :=x.2.2.2.isLt;omega⟩⟩

private theorem spare_inj : Function.Injective (spare (a:=a) (T:=T) (q:=q)) := by
  rintro ⟨t,i,f,j⟩ ⟨t',i',f',j'⟩ he
  have ht:t.val=t'.val:=congrArg (fun w=>w.1.val) he
  have eqt:=Fin.ext ht
  subst t'
  have hi:=congrArg (fun w=>w.2.1.val) he
  simp only [spare] at hi
  have eqi : i=i' := Fin.ext (by omega)
  subst i'
  have hf:=congrArg (fun w=>w.2.2.1.val) he
  simp only [spare] at hf
  have eqf : f=f' := Fin.ext (by omega)
  subst f'
  have hj:j.val=j'.val:=congrArg (fun w=>w.2.2.2.val) he
  have eqj : j=j' := Fin.ext hj; subst j'; rfl

private theorem disjointSpare (y:More a T q z) (x:Omitted a T q) : send y ≠ spare x := by
  intro he
  have hi:=congrArg (fun w=>w.2.1.val) he
  have hf:=congrArg (fun w=>w.2.2.1.val) he
  simp only [send,spare] at hi hf
  have hy:=min_cap y
  have hz:=bounds y
  omega

theorem charge (a:Shape) (T q z:ℕ) :
    Fintype.card (More a T q z) ≤ fee a T q z := by
  let both : More a T q z ⊕ Omitted a T q → Bin (delta a.j T q-(a.j-q)) (a.j-q) :=
    Sum.elim send spare
  have hinj : Function.Injective both := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (one he)
    · exact False.elim (disjointSpare x y he)
    · exact False.elim (disjointSpare y x he.symm)
    · exact congrArg Sum.inr (spare_inj he)
  have hc := (Fintype.card_le_of_injective both hinj).trans (cap _ _)
  rw [Fintype.card_sum] at hc
  have hr : rebate (delta a.j T q-(a.j-q)) (a.j-q) a.j ≤ Fintype.card (Omitted a T q) :=
    spareCard _ _
  unfold fee
  simp only
  omega

end
end Koala6986.Promote
