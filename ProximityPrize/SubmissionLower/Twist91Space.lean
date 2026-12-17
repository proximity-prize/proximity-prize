import ProximityPrize.SubmissionLower.Proof04Chart
import ProximityPrize.SubmissionLower.Jet91Indep

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial Finset Module
namespace Twisted
variable {k:Type*} [Field k]

def slope (d:ℕ) : Fin 5 → ℕ := fun i=>if i=4 then 2*d else 0
def gauge (D:Caps 2) : Weights 5 5 :=
  ⟨![1,Fin.val,Pi.single (4:Fin 5) 1,1+slope (D 0),Fin.val+slope (D 1)],0,rfl⟩

def box91 (D:Caps 2) : Caps 3 := ![D 0,D 1,0]

def face (D:Caps 2) (n:ℕ) (t:Caps 3) : Caps 5 :=
  ![t 0,t 1,t 2,t 0+(2*t 2-n)*D 0,t 1+(2*t 2-n)*D 1]

def debt (n:ℕ) (t:Caps 3) (h:ℕ):ℕ:=2*h+n-2*t 2

theorem face_add (D:Caps 2) (n:ℕ) (t a:Caps 3) (hn:n≤t 2):
    face D n (t+a) = face D n t + face D 0 a := by
  have he:2*(t 2+a 2)-n=2*t 2-n+2*a 2:=by omega
  funext i
  fin_cases i <;> simp only [face,Pi.add_apply,he,Nat.sub_zero,Nat.add_mul]
    <;> simp <;> ring

private theorem adjusted (H n h x y d:ℕ) (hn:n≤H) :
    x+(2*h+n-2*H)*d≤y ↔ x≤y ∧ x+2*h*d≤y+(2*H-n)*d:=by
  rw [show 2*h+n-2*H=2*h-(2*H-n) by omega,Nat.sub_mul]
  omega

theorem mem_gauge {D:Caps 2} {n:ℕ} {t:Caps 3} {e:E} (hn:n≤t 2):
    e ∈ (gauge D).lattice (face D n t) ↔
      total e + debt n t (e 4)*D 0≤t 0 ∧ index e+debt n t (e 4)*D 1≤t 1 ∧ e 4≤t 2:=by
  have h₀:e.weight ((gauge D).wt 0) = total e:=by
    simp [gauge,total,Finsupp.weight_eq_sum,Fin.sum_univ_five]
  have h₁:e.weight ((gauge D).wt 1) = index e:=by
    norm_num [gauge,index,Finsupp.weight_eq_sum,Fin.sum_univ_five,mul_comm]
  have h₂:e.weight ((gauge D).wt 2) = e 4:=by
    norm_num [gauge,Finsupp.weight_eq_sum,Fin.sum_univ_five,Pi.single_apply]
  have h₃:e.weight ((gauge D).wt 3) = total e + 2*(e 4)*D 0:=by
    norm_num [gauge,total,slope,Finsupp.weight_eq_sum,Fin.sum_univ_five];ring
  have h₄:e.weight ((gauge D).wt 4) = index e + 2*(e 4)*D 1:=by
    norm_num [gauge,index,slope,Finsupp.weight_eq_sum,Fin.sum_univ_five];ring
  change (∀i,e.weight ((gauge D).wt i) ≤ face D n t i) ↔ _
  rw [debt,adjusted _ _ _ _ _ _ hn,adjusted _ _ _ _ _ _ hn,
      ←h₃,←h₄,←h₀,←h₁,←h₂]
  refine ⟨fun h=>⟨⟨h 0,h 3⟩,⟨h 1,h 4⟩,h 2⟩,?_⟩

  rintro ⟨⟨a,b⟩,⟨c,d⟩,e⟩ i
  fin_cases i
  · exact a
  · exact c
  · exact e
  · exact b
  · exact d

theorem mem_plain {D:Caps 2} {t:Caps 3} {e:E} :
    e ∈ (gauge D).lattice (face D 0 t) ↔ e ∈ five.lattice t := by
  rw [mem_gauge (Nat.zero_le _),mem_five]
  by_cases h:e 4≤t 2
  · simp [debt, show 2*e 4≤2*t 2 by omega, Nat.sub_eq_zero_of_le]
  simp [h]

theorem plain (k:Type*) [Field k] (D:Caps 2) (t:Caps 3) :
    (gauge D).box k (face D 0 t) = five.box k t := by
  simp only [Weights.box, show (gauge D).lattice (face D 0 t)=five.lattice t from
    Set.ext (fun _=>mem_plain)]

def tag (A:Jets k 5) (n:ℕ) (t:Caps 3) : Jets k 5 →ₗ[k] Jets k 5 :=
  (basisMonomials (Fin 5) k).constr k (fun e=>monomial e 1 * A^debt n t (e 4))

def space (A:Jets k 5) (D:Caps 2) (n:ℕ) (t:Caps 3) :=
  ((gauge D).box k (face D n t)).map (tag A n t)

instance (A:Jets k 5) (D:Caps 2) (n:ℕ) (t:Caps 3): Module.Finite k (space A D n t) :=
  by unfold space; infer_instance

variable {A:Jets k 5} {D:Caps 2} {n:ℕ} {t:Caps 3}

theorem tag_mono (A:Jets k 5) (n:ℕ) (t:Caps 3) (e:E) :
    tag A n t (monomial e 1) = monomial e 1 * A^debt n t (e 4) :=
  Basis.constr_basis (basisMonomials (Fin 5) k) k _ e

theorem tag_inj (ha:A∈five.box k (box91 D)) (hz:A≠0) (n:ℕ) (t:Caps 3) :
    Function.Injective (tag A n t) := by
  apply Basis.injective_constr_of_linearIndependent
  apply Jet91.twisted_independent 4 hz
  intro e he
  have hh:= (mem_five.mp ((mem_restrictSupport_iff k).mp ha he)).2.2
  exact Nat.eq_zero_of_le_zero hh

theorem rank_space (ha:A∈five.box k (box91 D)) (hz:A≠0) (n:ℕ) (t:Caps 3) :
    finrank k (space A D n t) = (gauge D).count (face D n t) :=
  (Submodule.equivMapOfInjective _ (tag_inj ha hz n t) _).finrank_eq.symm.trans
    ((gauge D).rank_box _ _)

theorem space_le {V:Submodule k (Jets k 5)}
    (hn:n≤t 2)
    (h:∀e:E,total e + debt n t (e 4)*D 0≤t 0 → index e+debt n t (e 4)*D 1≤t 1 →
      e 4 ≤ t 2 → monomial e 1 * A^debt n t (e 4) ∈ V) :
    space A D n t ≤ V := by
  rw [space,Submodule.map_le_iff_le_comap,Weights.box,restrictSupport_eq_span,Submodule.span_le]
  rintro _ ⟨e,he,rfl⟩
  obtain ⟨x,y,z⟩:= (mem_gauge hn).mp he
  rw [SetLike.mem_coe,Submodule.mem_comap,tag_mono]
  exact h e x y z

theorem member {e:E} (hn:n≤t 2)
    (hb:total e + debt n t (e 4)*D 0≤t 0)
    (hj:index e + debt n t (e 4)*D 1≤t 1) (hh:e 4≤t 2) :
    monomial e 1 * A^debt n t (e 4) ∈ space A D n t := by
  apply Submodule.mem_map.mpr
  refine ⟨monomial e 1,?_,tag_mono _ _ _ _⟩
  rw [Weights.box,restrictSupport_eq_span]
  exact Submodule.subset_span ⟨e,(mem_gauge hn).mpr ⟨hb,hj,hh⟩,rfl⟩

private theorem promote_aux (ha:A∈five.box k (box91 D)) (hn:n≤t 2)
    (s:ℕ) (e:E) (d:ℕ) (hs:d=debt n t (e 4)+s)
    (hb:total e + d*D 0≤t 0) (hj:index e + d*D 1≤t 1) (hh:e 4≤t 2) :
    monomial e 1 * A^d ∈ space A D n t := by
  induction s generalizing e d with
  | zero =>
    rw [hs, Nat.add_zero] at hb hj ⊢
    exact member hn hb hj hh
  | succ s ih =>
    let V := (space A D n t).comap
      (LinearMap.mulLeft k (monomial e 1 * A^(debt n t (e 4)+s)))
    have h:five.box k (box91 D) ≤ V := by
      rw [Weights.box,restrictSupport_eq_span,Submodule.span_le]
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨u,v,w⟩ := mem_five.mp hx
      change total x≤D 0 at u
      change index x≤D 1 at v
      change x 4≤0 at w
      change monomial e (1:k) * A^(debt n t (e 4)+s) * monomial x 1 ∈ space A D n t
      rw [mul_right_comm,monomial_mul_monomial,one_mul]
      have h4 : (e+x) 4=e 4 := by rw [Finsupp.add_apply,Nat.eq_zero_of_le_zero w,Nat.add_zero]
      have hb' : d = debt n t (e 4)+s+1 := by omega
      rw [hb',Nat.add_mul,one_mul] at hb hj
      apply ih (e+x) _ (by rw [h4])
      · simp only [total,Finsupp.add_apply] at u hb ⊢
        omega

      · simp only [index,Finsupp.add_apply] at v hj ⊢
        omega
      · exact h4.le.trans hh
    rw [hs,show debt n t (e 4)+s.succ=debt n t (e 4)+s+1 by omega,pow_succ,←mul_assoc]
    exact h ha

theorem promote (ha:A∈five.box k (box91 D)) (hn:n≤t 2)
    (e:E) (d:ℕ) (hs:debt n t (e 4)≤d)
    (hb:total e + d*D 0≤t 0) (hj:index e + d*D 1≤t 1) (hh:e 4≤t 2) :
    monomial e 1 * A^d ∈ space A D n t :=
  promote_aux ha hn (d-debt n t (e 4)) e d (by omega) hb hj hh

theorem space_sub (ha:A∈five.box k (box91 D)) (hn:n≤t 2) :
    space A D n t ≤ five.box k t := by
  apply space_le hn
  intro e x y z
  have he : monomial e (1:k)∈five.box k ![total e,index e,e 4] := by
    rw [Weights.box,restrictSupport_eq_span]
    exact Submodule.subset_span ⟨e,mem_five.mpr ⟨le_rfl,le_rfl,le_rfl⟩,rfl⟩
  refine five.box_mono k ?_ (five.mul_box he (five.pow_box ha _))
  intro i
  fin_cases i <;> simp [box91] <;> assumption

theorem absorb {u a:Caps 3} {m:ℕ} (ha:A∈five.box k (box91 D)) (hn:n≤t 2)
    (hm:m≤u 2) (le:t+a≤u) (hi:2*(t 2+a 2)+m≤2*u 2+n)
    {g z:Jets k 5} (hg:g∈five.box k a) (hz:z∈space A D n t) :
    g*z ∈ space A D m u := by
  suffices hh:space A D n t ≤ (space A D m u).comap (LinearMap.mulLeft k g) from hh hz
  apply space_le hn
  intro e b j h
  suffices hq : five.box k a ≤ (space A D m u).comap
      (LinearMap.mulRight k (monomial e 1 * A^debt n t (e 4))) from hq hg
  rw [Weights.box,restrictSupport_eq_span,Submodule.span_le]
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨r,s,p⟩ := mem_five.mp hf
  change monomial f (1:k) * (monomial e 1 * A^debt n t (e 4)) ∈ space A D m u
  rw [←mul_assoc,monomial_mul_monomial,one_mul]
  have x:=le 0
  have y:=le 1
  have v:=le 2
  simp only [Pi.add_apply] at x y v
  apply promote ha hm
  · simp only [debt,Finsupp.add_apply];omega
  · simp only [total,Finsupp.add_apply] at r b ⊢;omega
  · simp only [index,Finsupp.add_apply] at s j ⊢;omega
  · rw [Finsupp.add_apply];omega

theorem act {a:Caps 3} (ha:A∈five.box k (box91 D)) (hn:n≤t 2)
    {g z:Jets k 5} (hg:g∈five.box k a) (hz:z∈space A D n t) :
    g*z ∈ space A D n (t+a) :=
  absorb ha hn (by simp only [Pi.add_apply];omega) le_rfl (by simp) hg hz

theorem mono (ha:A∈five.box k (box91 D)) (hn:n≤t 2) {u:Caps 3} (h:t≤u):
    space A D n t ≤ space A D n u := by
  apply space_le hn
  intro e b j v
  apply promote ha (hn.trans (h 2))
  · exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (h 2)) _
  · exact b.trans (h 0)
  · exact j.trans (h 1)
  · exact v.trans (h 2)

def along (A:Jets k 5) (D:Caps 2) (ha:A∈five.box k (box91 D))
    (v:Caps 3) (hv:∀i,0<v i) (h:v 2=1):Slices k (Jets k 5) where
  space n:=space A D n (n • v)
  finite _:=inferInstance
  mono:=by
    intro m n hmn
    apply space_le (by simp [h])
    intro e b j v'
    apply promote ha (by simp [h])
    · simp [debt,h];omega
    · exact b.trans (by simp only [Pi.smul_apply,smul_eq_mul]; exact Nat.mul_le_mul_right _ hmn)
    · exact j.trans (by simp only [Pi.smul_apply,smul_eq_mul]; exact Nat.mul_le_mul_right _ hmn)
    · exact v'.trans (by simp [h];omega)
  shift:=by
    intro g
    let d:=Finset.univ.sup (five.degrees g)
    have hd (i:Fin 3):five.degrees g i ≤ d :=
      Finset.le_sup (f:=five.degrees g) (Finset.mem_univ _)
    refine ⟨2*d,?_⟩
    intro n x hx
    apply absorb ha (by simp [h]) (by simp [h]) _ _
      (five.mem_box.mpr (le_refl (five.degrees g))) hx
    · rw [add_smul]
      intro i
      change n*v i + five.degrees g i ≤ n*v i +(2*d)*v i
      have he := Nat.le_mul_of_pos_right (2*d) (hv i)
      have he' := hd i
      omega
    · have := hd 2
      simp [h]
      omega

def step (b j:ℕ) : Caps 2 := ![b-2,j-6]

end Twisted

variable {k:Type*} [Field k]
open Twisted
def chart91 (A:Jets k 4) {b j:ℕ} (hb:2≤b) (hj:3≤j):Slices k (Jets k 5) := by
  classical
  exact if h:up A ∈ five.box k (box91 (step b j)) then
    Twisted.along (up A) (step b j) h (graphDirection b j) (graphDirection_pos hb hj) rfl
  else five.along k (graphDirection b j) (graphDirection_pos hb hj)

theorem chart91_eq (A:Jets k 4) {b j:ℕ} (hb:2≤b) (hj:3≤j)
    (hA:up A ∈ five.box k ![b-2,j-6,0]) (n:ℕ) :
    (chart91 A hb hj).space n = Twisted.space (up A) (Twisted.step b j) n
      (n • graphDirection b j) := by
  rw [chart91,dif_pos (show up A∈five.box k (box91 (step b j)) from hA)]
  rfl
namespace Twisted

end Twisted
theorem chart91_mem {b j n:ℕ} {A:Jets k 4} (hb:2≤b) (hj:3≤j)
    (hA:up A ∈ five.box k ![b-2,j-6,0]) (e:E) (d:ℕ)
    (hd:2*e 4-n≤d)
    (h₁:total e+d*(b-2)≤n*(b-1)) (h₂:index e+d*(j-6)≤n*(j-2)) (h₃:e 4≤n) :
    monomial e 1 * (up A)^d ∈ (chart91 A hb hj).space n := by
  rw [chart91_eq A hb hj hA]
  have ha:up A ∈ five.box k (box91 (step b j)):=hA
  refine promote ha ?_ e d ?_ ?_ ?_ ?_
  · simp [graphDirection]
  · simp [debt,graphDirection];omega
  · exact h₁
  · exact h₂
  · simpa [graphDirection] using h₃
namespace Twisted











end Twisted

end
end Koala6979.Proof04

