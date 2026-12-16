import ProximityPrize.SubmissionLower.Merge03Cycle

/-! A graph chart has four auxiliary slots and one unrestricted polynomial.
For the unrestricted slot a total degree smaller than the index is possible.
The difference between its true sumset and the sum of its caps lies in
a bounded thickness around intersections of pairs of supporting faces. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace Koala6989
noncomputable section
open Contact83Low48BentLattice
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

abbrev plus := Contact83Low48BentLattice.Add
def B (m:Exponent) := m 0 + m 1 + m 2 + m 3 + m 4
def J (m:Exponent) := m 1 + 2*m 2 + 3*m 3 + 4*m 4
def T (m:Exponent) := m 3 + 2*m 4

def faces (y:Cap) (w:ℕ) (m:Exponent):Prop :=
  (2*y.1.b < B m ∧ 2*y.1.j < J m) ∨
  (2*y.1.b < B m ∧ 2*y.1.t < T m) ∨
  (2*y.1.b < B m ∧ m 0 < w) ∨
  (2*y.1.j < J m ∧ m 2 < w) ∨
  (2*y.1.j < J m ∧ m 3 < w) ∨
  (2*y.1.t < T m ∧ m 3 < w)

def pack (a b c d e:ℕ):Exponent := Finsupp.equivFunOnFinite.symm ![a,b,c,d,e]
private theorem unpack (u v:Exponent) (h0:u 0≤v 0) (h1:u 1≤v 1)
    (h2:u 2≤v 2) (h3:u 3≤v 3) (h4:u 4≤v 4):u≤v:=by
  intro i
  fin_cases i <;> assumption

private theorem pieces (y:Cap) (s:Shape) (n:ℕ) {m u:Exponent}
    (hu:u∈latticePoints (s,0)) (hle:n • u ≤ m)
    (hB:B m ≤ 2*y.1.b + n*B u) (hJ:J m ≤ 2*y.1.j + n*J u)
    (hT:T m ≤ 2*y.1.t + n*T u) (hH:m 4≤2*y.2) :
    m ∈ latticePoints y + n • latticePoints (s,0) := by
  refine Set.mem_add.mpr ⟨m-n • u,?_,n • u,Set.nsmul_mem_nsmul hu,tsub_add_cancel_of_le hle⟩
  have h0:=hle 0
  have h1:=hle 1
  have h2:=hle 2
  have h3:=hle 3
  have h4:=hle 4
  simp only [coords,Finsupp.tsub_apply,Finsupp.nsmul_apply,smul_eq_mul] at *
  simp only [B,J,T,mul_add,mul_left_comm n _ (u _)] at *
  omega

theorem on_edge (y:Cap) (s:Shape) (n w:ℕ)
    (h₁:s.j ≤ 2*s.b+s.t) (h₂:3*s.t ≤ s.j)
    (hb:2*(n*s.b)<w) (hj:2*(n*s.j)<w) {m:Exponent}
    (h:m∈latticePoints (plus y (Scale n (s,0))))
    (no:m ∉ latticePoints y + n • latticePoints (s,0)) : faces y w m := by
  simp only [coords,plus,Contact83Low48BentLattice.Add,Shape.plus,Scale,Shape.scale,
    Nat.mul_zero,Nat.add_zero] at h
  have hu:=Nat.mul_le_mul_left n h₁
  have ht:=Nat.mul_le_mul_left n h₂
  have he:=Nat.mul_sub_left_distrib n s.j (3*s.t)
  simp only [mul_add,mul_left_comm n 2,mul_left_comm n 3] at hu ht he
  by_cases a:2*y.1.b < B m
  · by_cases b:2*y.1.j < J m
    · exact Or.inl ⟨a,b⟩
    by_cases c:2*y.1.t < T m
    · exact Or.inr (Or.inl ⟨a,c⟩)
    by_cases d:m 0 < w
    · exact Or.inr (Or.inr (Or.inl ⟨a,d⟩))
    apply False.elim ∘ no
    apply pieces y s n (u:=pack (2*s.b) 0 0 0 0)
    all_goals first | apply unpack | skip
    all_goals simp [coords,pack,B,J,T,mul_left_comm n 2] at * <;> omega
  by_cases b:2*y.1.j < J m
  · by_cases c:m 2 < w
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,c⟩)))
    by_cases d:m 3 < w
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,d⟩))))
    apply False.elim ∘ no
    apply pieces y s n (u:=pack 0 0 (s.j-3*s.t) (2*s.t) 0)
    all_goals first | apply unpack | skip
    all_goals simp [coords,pack,B,J,T,mul_add,mul_left_comm n 2,mul_left_comm n 3] at * <;> omega
  by_cases c:2*y.1.t < T m
  · by_cases d:m 3 < w
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c,d⟩))))
    apply False.elim ∘ no
    apply pieces y s n (u:=pack 0 0 0 (2*s.t) 0)
    all_goals first | apply unpack | skip
    all_goals simp [coords,pack,B,J,T,mul_add,mul_left_comm n 2,mul_left_comm n 3] at * <;> omega
  exfalso
  exact no (Set.mem_add.mpr ⟨m,(coords _ _).mpr ⟨le_of_not_gt a,le_of_not_gt b,le_of_not_gt c,h.2.2.2⟩,
    n • (0:Exponent),Set.nsmul_mem_nsmul (zero_mem _),by simp⟩)
abbrev Ticket (w r:ℕ) := Fin 6 × Fin w × Fin w × Fin r × Fin r × Fin r

def restore (y:Cap) {w r:ℕ} (a:Ticket w r):Exponent:=
  let (k,p,q,u,v,z):=a
  let i:ℕ:=p.val
  let j:ℕ:=q.val
  let a:ℕ:=u.val
  let b:ℕ:=v.val
  let c:ℕ:=z.val
  let m:=2*y.1.b+i
  let n:=2*y.1.j+j
  let t:=2*y.1.t+j
  match k.val with
  | 0 => let d:=n-(2*a+3*b+4*c); pack (m-(d+a+b+c)) d a b c
  | 1 => let d:=t-2*c; pack (m-(a+b+d+c)) a b d c
  | 2 => pack j (m-(j+a+b+c)) a b c
  | 3 => pack a (2*y.1.j+i-(2*j+3*b+4*c)) j b c
  | 4 => pack a (2*y.1.j+i-(2*b+3*j+4*c)) b j c
  | _ => pack a b c j ((2*y.1.t+i-j)/2)

private theorem restores {y:Cap} {w r:ℕ} {m:Exponent}
    (h:faces y w m) (h0:B m < r)
    (h1:B m - 2*y.1.b < w) (h2:J m - 2*y.1.j < w) (h3:T m - 2*y.1.t < w):
    m ∈ Set.range (restore y (w:=w) (r:=r)) := by
  let a:Fin r:=⟨m 0,by unfold B at h0;omega⟩
  let b:Fin r:=⟨m 1,by unfold B at h0;omega⟩
  let c:Fin r:=⟨m 2,by unfold B at h0;omega⟩
  let d:Fin r:=⟨m 3,by unfold B at h0;omega⟩
  let e:Fin r:=⟨m 4,by unfold B at h0;omega⟩
  let x:Fin w:=⟨B m-2*y.1.b,h1⟩
  let u:Fin w:=⟨J m-2*y.1.j,h2⟩
  let v:Fin w:=⟨T m-2*y.1.t,h3⟩
  rcases h with ⟨hb,hj⟩|⟨hb,ht⟩|⟨hb,h₀⟩|⟨hj,h₂⟩|⟨hj,h₃⟩|⟨ht,h₃⟩
  · refine ⟨(0,x,u,c,d,e),?_⟩
    ext i
    fin_cases i <;> simp [restore,x,u,c,d,e,pack,B,J] at * <;> omega
  · refine ⟨(1,x,v,b,c,e),?_⟩
    ext i
    fin_cases i <;> simp [restore,x,v,b,c,e,pack,B,T] at * <;> omega
  · refine ⟨(2,x,⟨m 0,h₀⟩,c,d,e),?_⟩
    ext i
    fin_cases i <;> simp [restore,x,c,d,e,pack,B] at * <;> omega
  · refine ⟨(3,u,⟨m 2,h₂⟩,a,d,e),?_⟩
    ext i
    fin_cases i <;> simp [restore,u,a,d,e,pack,J] at * <;> omega
  · refine ⟨(4,u,⟨m 3,h₃⟩,a,c,e),?_⟩
    ext i
    fin_cases i <;> simp [restore,u,a,c,e,pack,J] at * <;> omega
  · refine ⟨(5,v,⟨m 3,h₃⟩,a,b,c),?_⟩
    ext i
    fin_cases i <;> simp [restore,v,a,b,c,pack,T] at * <;> omega

theorem lattice_subset (y:Cap) (s:Shape) (n:ℕ) :
    latticePoints y + n • latticePoints (s,0) ⊆ latticePoints (plus y (Scale n (s,0))) := by
  induction n with
  | zero =>
    simp [plus,Contact83Low48BentLattice.Add,Shape.plus,Scale,Shape.scale]
  | succ n ih =>
    rw [succ_nsmul, ←add_assoc]
    intro m hm
    obtain ⟨u,hu,v,hv,rfl⟩:=Set.mem_add.mp hm
    have hu':=ih hu
    simp only [coords,plus,Contact83Low48BentLattice.Add,Shape.plus,Scale,Shape.scale,
      Finsupp.add_apply,Nat.succ_mul] at hu' hv ⊢
    omega

theorem edge_loss (y:Cap) (s:Shape) (n w r:ℕ)
    (h₁:s.j ≤ 2*s.b+s.t) (h₂:3*s.t ≤ s.j)
    (hb:2*(n*s.b)<w) (hj:2*(n*s.j)<w) (hr:2*(y.1.b+n*s.b)<r):
    (latticePoints (plus y (Scale n (s,0)))).ncard ≤
    (latticePoints y + n • latticePoints (s,0)).ncard + 6*w*w*r^3 := by
  let A:=latticePoints y + n • latticePoints (s,0)
  let W:=Set.range (restore y (w:=w) (r:=r))
  have sub:latticePoints (plus y (Scale n (s,0))) ⊆ A ∪ W:=by
    intro m hm
    by_cases q:m∈A
    · exact Or.inl q
    right
    have h:=on_edge y s n w h₁ h₂ hb hj hm q
    have ht:=Nat.mul_le_mul_left n h₂
    rw [mul_left_comm n 3] at ht
    simp only [coords,plus,Contact83Low48BentLattice.Add,Shape.plus,Scale,Shape.scale] at hm
    apply restores h <;> simp only [B,J,T] <;> omega
  have hw:W.ncard≤6*w*w*r^3:=by
    unfold W
    rw [← Set.image_univ]
    refine le_trans (Set.ncard_image_le (Set.finite_univ)) ?_
    rw [Set.ncard_univ]
    simp only [Ticket,Nat.card_prod,Nat.card_fin]
    exact le_of_eq (by ring)
  have hf:A.Finite:=(Contact83Low48BentLattice.finite _).subset (lattice_subset y s n)
  refine (Set.ncard_le_ncard sub (hf.union (Set.finite_range _))).trans ?_
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hw _)

end
end Koala6989
