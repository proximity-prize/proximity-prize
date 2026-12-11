import Mathlib.Tactic.ClearExcept
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.Low48BentSupport
import ProximityPrize.SubmissionLower.PortHighFinish

set_option Elab.async true
-- merged module: Low48BentCycle
section
section ZMerged_Low49ActiveSplit
set_option Elab.async true

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Low49ActiveSplit

private theorem distribute {n al ah bl bh : ℕ} (ha : al ≤ ah) (hb : bl ≤ bh)
    (hl : al + bl ≤ n) (hh : n ≤ ah + bh) :
    ∃ a b, a+b=n ∧ al≤a ∧ a≤ah ∧ bl≤b ∧ b≤bh := by
  let a := max al (n-bh)
  exact ⟨a,n-a,by dsimp [a]; omega⟩

private theorem distribute_under {n a b : ℕ} (h : n ≤ a+b)
    (hp : a%2=0 ∨ b%2=0) :
    ∃ x y, x+y=n ∧ x≤a ∧ y≤b ∧ (x%2=0 ∨ y%2=0) := by
  rcases hp with ha|hb
  · let x := min n a
    exact ⟨x,n-x,by dsimp [x]; omega⟩
  · let y := min n b
    exact ⟨n-y,y,by dsimp [y]; omega⟩

private theorem distribute_over {n al ah bl bh : ℕ} (ha : al≤ah) (hb : bl≤bh)
    (hl : al+bl≤n) (hh : n≤ah+bh) (he : ah%2=0 ∧ bh%2=0)
    (hp : al%2=0 ∨ bl%2=0) :
    ∃ x y, x+y=n ∧ al≤x ∧ x≤ah ∧ bl≤y ∧ y≤bh ∧ (x%2=0 ∨ y%2=0) := by
  by_cases hn : n%2=0
  · rcases hp with hA|hB
    · let x := min ah (n-bl)
      let w := x - x%2
      exact ⟨w,n-w,by dsimp [w,x]; omega⟩
    · let y := min bh (n-al)
      let w := y-y%2
      exact ⟨n-w,w,by dsimp [w,y]; omega⟩
  · obtain ⟨x,y,hx,ha,hxa,hb,hyb⟩ := distribute ha hb hl hh
    exact ⟨x,y,hx,ha,hxa,hb,hyb,by omega⟩

private theorem split_secondary {y z ja jb ta tb ca cb : ℕ}
    (hja : 3*ta≤ja ∧ 2*ca≤ja ∧ ca≤2*ta)
    (hjb : 3*tb≤jb ∧ 2*cb≤jb ∧ cb≤2*tb)
    (hev : ja%2=0 ∧ jb%2=0 ∧ ta%2=0 ∧ tb%2=0 ∧ ca%2=0 ∧ cb%2=0)
    (hp : (ca/2)%2=0 ∨ (cb/2)%2=0)
    (h : z≤ta+tb ∧ 2*y+3*z≤ja+jb) :
    ∃ ya yb za zb,
      ya+yb=y ∧ za+zb=z ∧ za≤ta ∧ zb≤tb ∧ 2*ya+3*za≤ja ∧ 2*yb+3*zb≤jb ∧
      (if y+2*z≤ca+cb then ya+2*za≤ca ∧ yb+2*zb≤cb
       else ca≤ya+2*za ∧ cb≤yb+2*zb) := by
  by_cases hc : y+2*z≤ca+cb
  · obtain ⟨za,zb,hz,_,hza,_,hzb⟩ := distribute (n:=z) (al:=0) (bl:=0)
      (ah:=ca/2) (bh:=cb/2) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨ya,yb,hy,_,hya,_,hyb⟩ := distribute (n:=y) (al:=0) (bl:=0)
      (ah:=ca-2*za) (bh:=cb-2*zb) (by omega) (by omega) (by omega) (by omega)
    exact ⟨ya,yb,za,zb,hy,hz,by omega,by omega,by omega,by omega,by simp only [hc,ite_true]; omega⟩
  · have hs : ∃ za zb, za+zb=z ∧ za≤ta ∧ zb≤tb ∧
        (ca-2*za)+(cb-2*zb) = ca+cb-2*z ∧ (za%2=0 ∨ zb%2=0) := by
      by_cases hz : 2*z≤ca+cb
      · obtain ⟨za,zb,hz',hza,hzb,hep⟩ :=
          distribute_under (n:=z) (a:=ca/2) (b:=cb/2) (by omega) hp
        exact ⟨za,zb,hz',by omega,by omega,by omega,hep⟩
      · obtain ⟨za,zb,hz',hza,hza',hzb,hzb',hep⟩ := distribute_over
          (al:=ca/2) (bl:=cb/2) (ah:=ta) (bh:=tb)
          (by omega) (by omega) (by omega) h.1 ⟨hev.2.2.1,hev.2.2.2.1⟩ hp
        exact ⟨za,zb,hz',hza',hzb',by omega,hep⟩
    obtain ⟨za,zb,hz,hza,hzb,hsmall,hParity⟩ := hs
    have hhalves : (ja-3*za+ (jb-3*zb))/2 = (ja-3*za)/2+(jb-3*zb)/2 := by omega
    obtain ⟨ya,yb,hy,hya,hya',hyb,hyb'⟩ := distribute (n:=y)
      (al:=ca-2*za) (bl:=cb-2*zb) (ah:=(ja-3*za)/2) (bh:=(jb-3*zb)/2)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨ya,yb,za,zb,hy,hz,hza,hzb,by omega,by omega,by simp only [hc,ite_false]; omega⟩

theorem split {x y z ja jb ta tb ca cb : ℕ}
    (hja : 3*ta≤ja ∧ 2*ca≤ja ∧ ca≤2*ta)
    (hjb : 3*tb≤jb ∧ 2*cb≤jb ∧ cb≤2*tb)
    (hev : ja%2=0 ∧ jb%2=0 ∧ ta%2=0 ∧ tb%2=0 ∧ ca%2=0 ∧ cb%2=0)
    (hp : (ca/2)%2=0 ∨ (cb/2)%2=0)
    (h : z≤ta+tb ∧ x+2*y+3*z≤ja+jb) :
    ∃ xa xb ya yb za zb,
      xa+xb=x ∧ ya+yb=y ∧ za+zb=z ∧ za≤ta ∧ zb≤tb ∧
      xa+2*ya+3*za≤ja ∧ xb+2*yb+3*zb≤jb ∧
      (xa+ya+za-(ja-ca))+(xb+yb+zb-(jb-cb)) = x+y+z-(ja+jb-(ca+cb)) := by
  obtain ⟨ya,yb,za,zb,hy,hz,hza,hzb,hya,hyb,hr⟩ :=
    split_secondary (y:=y) (z:=z) hja hjb hev hp (by omega)
  let aa := ja-ca-(ya+za)
  let ab := jb-cb-(yb+zb)
  let ma := ja-(2*ya+3*za)
  let mb := jb-(2*yb+3*zb)
  by_cases hc : y+2*z≤ca+cb
  · simp only [hc,ite_true] at hr
    by_cases hl : x+y+z≤ja+jb-(ca+cb)
    · obtain ⟨xa,xb,hx,_,hxa,_,hxb⟩ := distribute (n:=x) (al:=0) (bl:=0)
        (ah:=aa) (bh:=ab) (by omega) (by omega) (by omega) (by dsimp [aa,ab]; omega)
      exact ⟨xa,xb,ya,yb,za,zb,hx,hy,hz,hza,hzb,by dsimp [aa] at hxa; omega,
        by dsimp [ab] at hxb; omega,by dsimp [aa,ab] at *; omega⟩
    · obtain ⟨xa,xb,hx,hxa,hxa',hxb,hxb'⟩ := distribute (n:=x) (al:=aa) (bl:=ab)
        (ah:=ma) (bh:=mb) (by dsimp [aa,ma]; omega) (by dsimp [ab,mb]; omega)
        (by dsimp [aa,ab]; omega) (by dsimp [ma,mb]; omega)
      exact ⟨xa,xb,ya,yb,za,zb,hx,hy,hz,hza,hzb,by dsimp [ma] at hxa'; omega,
        by dsimp [mb] at hxb'; omega,by dsimp [aa,ab] at *; omega⟩
  · simp only [hc,ite_false] at hr
    obtain ⟨xa,xb,hx,_,hxa,_,hxb⟩ := distribute (n:=x) (al:=0) (bl:=0)
      (ah:=ma) (bh:=mb) (by omega) (by omega) (by omega) (by dsimp [ma,mb]; omega)
    exact ⟨xa,xb,ya,yb,za,zb,hx,hy,hz,hza,hzb,by dsimp [ma] at hxa; omega,
      by dsimp [mb] at hxb; omega,by dsimp [ma,mb] at *; omega⟩

end Low49ActiveSplit

end ZMerged_Low49ActiveSplit

section ZMerged_Low48BentCycle
set_option Elab.async true

-- merged module Low49ActiveLattice
section Merged_Low49ActiveLattice
set_option Elab.async true

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Low49ActiveLattice
open Low48BentLattice
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

def Fits (a : Cap) (c : ℕ) : Prop :=
  a.1.j + c ≤ a.1.b ∧ 3*a.1.t ≤ a.1.j ∧ 2*c ≤ a.1.j ∧ c + 2*a.2 ≤ 2*a.1.t ∧ 2*a.2 ≤ c ∧ c%2=0

def Active (m : Exponent) : ℕ := m 1 + m 2 + m 3

def points (a : Cap) (c : ℕ) : Set Exponent :=
  {m | m ∈ latticePoints a ∧ m 0 + 2*Active m + 3*m 4 + 2*c ≤ 2*a.1.b + 2*a.1.j}

theorem fits_add {a b : Cap} {c c' : ℕ} (ha : Fits a c) (hb : Fits b c') :
    Fits (Low48BentLattice.Add a b) (c+c') := by
  obtain ⟨ha₁,ha₂,ha₃,ha₄,ha₅,ha₆⟩ := ha
  obtain ⟨hb₁,hb₂,hb₃,hb₄,hb₅,hb₆⟩ := hb
  simp only [Fits, Low48BentLattice.Add, Shape.plus]
  omega

theorem finite (a : Cap) (c : ℕ) : (points a c).Finite :=
  (Low48BentLattice.finite a).subset fun _ hm => hm.1

instance (a : Cap) (c : ℕ) : Finite (points a c) := (finite a c).to_subtype

private theorem clipBound {u a h c b j p : ℕ}
    (hp : p = a - ((2*j-4*h)-(2*c-2*h)))
    (_hj : 4*h ≤ 2*j) (hc : 2*h ≤ 2*c) (hd : 2*c+2*h ≤ 2*j)
    (hu : u + a + h + p ≤ 2*b) :
    u + a + h ≤ 2*b ∧ u+2*a+3*h+2*c ≤ 2*b+2*j := by omega

private theorem join_threshold {ja jb ca cb h h' t : ℕ}
    (ha : 4*h≤2*ja ∧ 2*h≤2*ca) (hb : 4*h'≤2*jb ∧ 2*h'≤2*cb)
    (ht : h+h'=t) :
    (2*ja-4*h)+(2*jb-4*h')-((2*ca-2*h)+(2*cb-2*h')) =
      2*(ja+jb)-2*(ca+cb)-2*t := by omega

private theorem zero_fit {B J a h c u : ℕ}
    (hb : u+a+h≤B) (hc : u+2*a+3*h+c≤B+J) :
    u+a+h+(a-(J-c-2*h))≤B := by omega

private theorem split_zero {u a b ca cb : ℕ} (ha : a≤ca) (hb : b≤cb)
    (h : u+a+b≤ca+cb) :
    let v := min u (ca-a)
    v+(u-v)=u ∧ v+a≤ca ∧ u-v+b≤cb := by
  dsimp
  omega

theorem add {a b : Cap} {c c' : ℕ} (ha : Fits a c) (hb : Fits b c') :
    points a c + points b c' = points (Low48BentLattice.Add a b) (c+c') := by
  ext m
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    simp only [points, Set.mem_ofPred_eq, coords, Active, Low48BentLattice.Add,
      Shape.plus, Finsupp.add_apply] at *
    omega
  · intro hm
    obtain ⟨haB,haJ,hacJ,hacT,hacH,haP⟩ := ha
    obtain ⟨hbB,hbJ,hbcJ,hbcT,hbcH,hbP⟩ := hb
    simp only [points, Set.mem_ofPred_eq, coords, Active, Low48BentLattice.Add, Shape.plus] at hm
    obtain ⟨⟨hmB,hmJ,hmT,hmH⟩,hmC⟩ := hm
    let h := min (m 4) (2*a.2)
    let h' := m 4-h
    have hh : h+h'=m 4 ∧ h≤2*a.2 ∧ h'≤2*b.2 := by dsimp [h,h']; omega
    have hA : 4*h≤2*a.1.j ∧ 2*h≤2*c ∧ 2*c+2*h≤2*a.1.j := by
      clear * - hh haJ hacJ hacT hacH
      omega
    have hB : 4*h'≤2*b.1.j ∧ 2*h'≤2*c' ∧ 2*c'+2*h'≤2*b.1.j := by
      clear * - hh hbJ hbcJ hbcT hbcH
      omega
    let ja := 2*a.1.j-4*h
    let jb := 2*b.1.j-4*h'
    let ta := 2*a.1.t-2*h
    let tb := 2*b.1.t-2*h'
    let ca := 2*c-2*h
    let cb := 2*c'-2*h'
    have haW : 3*ta≤ja ∧ 2*ca≤ja ∧ ca≤2*ta := by dsimp [ja,ta,ca]; omega
    have hbW : 3*tb≤jb ∧ 2*cb≤jb ∧ cb≤2*tb := by dsimp [jb,tb,cb]; omega
    have he : ja%2=0 ∧ jb%2=0 ∧ ta%2=0 ∧ tb%2=0 ∧ ca%2=0 ∧ cb%2=0 := by
      dsimp [ja,jb,ta,tb,ca,cb]
      omega
    have hodd : h%2=0 ∨ h'%2=0 := by dsimp [h,h']; omega
    have hParity : (ca/2)%2=0 ∨ (cb/2)%2=0 := by dsimp [ca,cb]; omega
    have hIn : m 3 ≤ ta+tb ∧ m 1+2*m 2+3*m 3 ≤ ja+jb := by
      dsimp [ta,tb,ja,jb]
      omega
    obtain ⟨x,x',y,y',t,t',hx,hy,ht,hta,htb,hja,hjb,hp⟩ :=
      Low49ActiveSplit.split (x:=m 1) (y:=m 2) (z:=m 3) haW hbW he hParity hIn
    let w := x+y+t
    let w' := x'+y'+t'
    let pa := w-(ja-ca)
    let pb := w'-(jb-cb)
    have hwa : w≤ja ∧ pa≤ca := by clear * - hja; dsimp [w,pa]; omega
    have hwb : w'≤jb ∧ pb≤cb := by clear * - hjb; dsimp [w',pb]; omega
    have hbs : w+h+pa ≤ 2*a.1.b := by
      clear * - hA hwa haB
      dsimp [ja,ca] at hwa
      omega
    have hbs' : w'+h'+pb ≤ 2*b.1.b := by
      clear * - hB hwb hbB
      dsimp [jb,cb] at hwb
      omega
    have hW : w+w' = m 1+m 2+m 3 := by
      unfold w w'
      rw [← hx,← hy,← ht]
      ac_rfl
    have hJ : ja+jb-(ca+cb) = 2*(a.1.j+b.1.j)-2*(c+c')-2*m 4 :=
      join_threshold ⟨hA.1,hA.2.1⟩ ⟨hB.1,hB.2.1⟩ hh.1
    have hp' : pa+pb = m 1+m 2+m 3 -
        (2*(a.1.j+b.1.j)-2*(c+c')-2*m 4) := by
      rw [← hJ]
      exact hp
    have hzero : m 0 + (w+h+pa) + (w'+h'+pb) ≤ 2*a.1.b+2*b.1.b := by
      have hs := zero_fit (B:=2*(a.1.b+b.1.b)) (J:=2*(a.1.j+b.1.j))
        (a:=m 1+m 2+m 3) (h:=m 4) (c:=2*(c+c')) (u:=m 0) (by clear * - hmB; omega) (by clear * - hmC; omega)
      rw [← hp',← hW,← hh.1, Nat.mul_add] at hs
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs
    let u := min (m 0) (2*a.1.b-(w+h+pa))
    let u' := m 0-u
    have hu : u+u'=m 0 ∧ u+w+h+pa≤2*a.1.b ∧ u'+w'+h'+pb≤2*b.1.b := by
      simpa only [u,u',Nat.add_assoc] using split_zero hbs hbs' hzero
    have hb₁ := clipBound (u:=u) (a:=w) (h:=h) (c:=c) (b:=a.1.b) (j:=a.1.j)
      (p:=pa) rfl hA.1 hA.2.1 hA.2.2 hu.2.1
    have hb₂ := clipBound (u:=u') (a:=w') (h:=h') (c:=c') (b:=b.1.b) (j:=b.1.j)
      (p:=pb) rfl hB.1 hB.2.1 hB.2.2 hu.2.2
    let v : Exponent := Finsupp.equivFunOnFinite.symm ![u,x,y,t,h]
    let v' : Exponent := Finsupp.equivFunOnFinite.symm ![u',x',y',t',h']
    refine ⟨v, ?_, v', ?_, ?_⟩
    · simp only [points, Set.mem_ofPred_eq, coords, Active]
      change (u+x+y+t+h≤2*a.1.b ∧ x+2*y+3*t+4*h≤2*a.1.j ∧ t+2*h≤2*a.1.t ∧ h≤2*a.2) ∧
        u+2*(x+y+t)+3*h+2*c≤2*a.1.b+2*a.1.j
      refine ⟨⟨?_,?_,?_,hh.2.1⟩,hb₁.2⟩
      · simpa only [w,Nat.add_assoc] using hb₁.1
      · clear * - hja hA
        dsimp [ja] at hja
        omega
      · clear * - hta hh hacH hacT
        dsimp [ta] at hta
        omega
    · simp only [points, Set.mem_ofPred_eq, coords, Active]
      change (u'+x'+y'+t'+h'≤2*b.1.b ∧ x'+2*y'+3*t'+4*h'≤2*b.1.j ∧ t'+2*h'≤2*b.1.t ∧ h'≤2*b.2) ∧
        u'+2*(x'+y'+t')+3*h'+2*c'≤2*b.1.b+2*b.1.j
      refine ⟨⟨?_,?_,?_,hh.2.2⟩,hb₂.2⟩
      · simpa only [w',Nat.add_assoc] using hb₂.1
      · clear * - hjb hB
        dsimp [jb] at hjb
        omega
      · clear * - htb hh hbcH hbcT
        dsimp [tb] at htb
        omega
    · ext i
      fin_cases i
      · exact hu.1
      · exact hx
      · exact hy
      · exact ht
      · exact hh.1

end Low49ActiveLattice

end Merged_Low49ActiveLattice

-- merged module Low48BentCycle
section Merged_Low48BentCycle

set_option Elab.async true

set_option autoImplicit false
set_option Elab.async true

namespace Low48BentCycle

noncomputable section

open K1_13_6 K1_13_6_2 MvPolynomial
open K1_13_6_2_4 (Exponent OfDim DimLE Component LengthAt sectionIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade Form unitGrade squarefree slotWeight piece gradedHilbert
  Represents TopNonnegative line positiveDiagonal component_mul_of_grade homogeneous_cut_exact
  forms_of_counts eq_sub_previous backwardDiff previous backwardDiff_degree_le previous_degree_le
  squarefree_degree backwardDiff_coeff_squarefree previous_coeff line_eval totalDegree_le_of_lines
  cube_extract positiveDiagonal_apply)
open scoped BigOperators Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra

abbrev Family := Fin 5 → Set Exponent

def diagonalExponents (B : Family) (t : Grade) : Set Exponent :=
  {m | ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
    (∀ i j, u i j ∈ B i) ∧ m = ∑ i, ∑ j, u i j}

instance diagonalExponentsFinite (B : Family) [∀ i, Finite (B i)] (t : Grade) :
    Finite (diagonalExponents B t) := by
  let addExponents (u : (i : Fin 5) → Fin (t i) → B i) : Exponent :=
    ∑ i, ∑ j, (u i j).val
  have heq : diagonalExponents B t = Set.range addExponents := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨fun i j => ⟨u i j, hu i j⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fun i j => (u i j).val, fun i j => (u i j).property, rfl⟩
  rw [heq]
  exact (Set.finite_range _).to_subtype
def mixedDegree (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (I : Finset (Fin 5)) : ℚ :=
  (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) *
    (MvPolynomial.affineHilbertPolynomial (Ideal.comap
      (MvPolynomial.monomialMap GeoField (diagonalExponents B (positiveDiagonal J)))
      P)).coeff I.card) / (2 : ℚ) ^ I.card
abbrev Generator (B : Family) := (i : Fin 5) × B i
abbrev SlotRing (B : Family) := MvPolynomial (Generator B) GeoField
instance (B : Family) [∀ i, Finite (B i)] : Finite (Generator B) := by
  infer_instance

def slot (B : Family) : Generator B → Fin 5 := Sigma.fst
def taggedMap (B : Family) : SlotRing B →ₐ[GeoField] GeoJets5 :=
  aeval fun v => monomial v.2.val 1
def gradedIdeal (B : Family) (P : Ideal GeoJets5) : Ideal (SlotRing B) :=
  ((P.comap (taggedMap B)).homogeneousCore (piece (slot B))).toIdeal
def diagonalIdeal (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (t : Grade) :=
  P.comap (monomialMap GeoField (diagonalExponents B t))
theorem gradedIdeal_homogeneous (B : Family) (P : Ideal GeoJets5) :
    (gradedIdeal B P).IsHomogeneous (piece (slot B)) :=
  ((P.comap (taggedMap B)).homogeneousCore (piece (slot B))).isHomogeneous
theorem gradedIdeal_mono (B : Family) {P Q : Ideal GeoJets5} (h : P ≤ Q) :
    gradedIdeal B P ≤ gradedIdeal B Q :=
  Ideal.homogeneousCore_mono _ (Ideal.comap_mono h)
theorem mem_gradedIdeal_of_grade {B : Family} {P : Ideal GeoJets5} {a : SlotRing B}
    {t : Grade} (ha : a ∈ piece (slot B) t) :
    a ∈ gradedIdeal B P ↔ taggedMap B a ∈ P := by
  constructor
  · intro h
    exact Ideal.toIdeal_homogeneousCore_le (piece (slot B)) (P.comap (taggedMap B)) h
  · intro h
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨t, ha⟩ h
open K1_13_6_2_4_1 (homogeneous_colon regular_colon square_colon)

private theorem gradedIdeal_colon {B : Family} {P Q : Ideal GeoJets5} {g : SlotRing B}
    {e : Grade} (hg : g ∈ piece (slot B) e)
    (h : ∀ a : GeoJets5, a * taggedMap B g ∈ P ↔ a ∈ Q) :
    (gradedIdeal B P).colon {g} = gradedIdeal B Q := by
  ext a
  rw [mem_iff_weightedHomogeneousComponent_mem _ _
      (homogeneous_colon (slot B) (gradedIdeal_homogeneous B P) hg),
    mem_iff_weightedHomogeneousComponent_mem _ _ (gradedIdeal_homogeneous B Q)]
  apply forall_congr'
  intro t
  let z := weightedHomogeneousComponent (slotWeight (slot B)) t a
  have hz : z ∈ piece (slot B) t := weightedHomogeneousComponent_mem _ _ _
  have hg' : g.IsWeightedHomogeneous (slotWeight (slot B)) e := hg
  have hzg : z * g ∈ piece (slot B) (t + e) :=
    (weightedHomogeneousComponent_isWeightedHomogeneous t a).mul hg'
  change z ∈ (gradedIdeal B P).colon {g} ↔ z ∈ gradedIdeal B Q
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_gradedIdeal_of_grade hzg,
    mem_gradedIdeal_of_grade hz, map_mul, h]
private theorem exists_slot_lift (B : Family) (i : Fin 5) (D : GeoJets5)
    (hD : ∀ m ∈ D.support, m ∈ B i) :
    ∃ g : SlotRing B, g ∈ piece (slot B) (unitGrade i) ∧ taggedMap B g = D := by
  classical
  let gen (m : D.support) : Generator B := ⟨i, ⟨m, hD m m.property⟩⟩
  refine ⟨∑ m : D.support, C (D.coeff m) * MvPolynomial.X (gen m), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro m _
    have hc : (C (D.coeff m) : SlotRing B).IsWeightedHomogeneous (slotWeight (slot B)) 0 :=
      isWeightedHomogeneous_C _ _
    have hx : (MvPolynomial.X (gen m) : SlotRing B).IsWeightedHomogeneous (slotWeight (slot B)) (unitGrade i) :=
      isWeightedHomogeneous_X GeoField (slotWeight (slot B)) (gen m)
    rw [mem_weightedHomogeneousSubmodule]
    simpa only [zero_add] using hc.mul hx
  · simp only [map_sum, map_mul, taggedMap, aeval_C, algebraMap_eq, aeval_X,
      C_mul_monomial, mul_one, gen]
    rw [Finset.sum_coe_sort D.support (fun m => monomial m (D.coeff m))]
    exact D.support_sum_monomial_coeff
theorem exists_regular_lifts (B : Family) (P : Ideal GeoJets5) (i : Fin 5) (D : GeoJets5)
    (hD : ∀ m ∈ D.support, m ∈ B i)
    (hD₂ : ∀ m ∈ (D ^ 2).support, m ∈ B i) (hr : IsLeftRegular (Ideal.Quotient.mk P D)) :
    ∃ f g : SlotRing B,
      f ∈ piece (slot B) (unitGrade i) ∧ g ∈ piece (slot B) (unitGrade i) ∧
      (gradedIdeal B P).colon {f} = gradedIdeal B P ∧
      gradedIdeal B P ⊔ Ideal.span {f} ≤ gradedIdeal B (sectionIdeal P (D ^ 2)) ∧
      (gradedIdeal B (sectionIdeal P (D ^ 2))).colon {g} = gradedIdeal B (sectionIdeal P D) ∧
      gradedIdeal B (sectionIdeal P (D ^ 2)) ⊔ Ideal.span {g} ≤ gradedIdeal B (sectionIdeal P D) := by
  classical
  obtain ⟨f, hf, hfmap⟩ := exists_slot_lift B i (D ^ 2) hD₂
  obtain ⟨g, hg, hgmap⟩ := exists_slot_lift B i D hD
  refine ⟨f, g, hf, hg, ?_, ?_, ?_, ?_⟩
  · apply gradedIdeal_colon hf
    intro a
    rw [hfmap]
    have h : IsLeftRegular (Ideal.Quotient.mk P (D ^ 2)) := by
      rw [map_pow]
      exact IsLeftRegular.pow 2 hr
    exact regular_colon h a
  · refine sup_le (gradedIdeal_mono B le_sup_left) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [mem_gradedIdeal_of_grade hf, hfmap]
    exact (le_sup_right : Ideal.span {D ^ 2} ≤ sectionIdeal P (D ^ 2))
      (Ideal.mem_span_singleton_self _)
  · apply gradedIdeal_colon hg
    intro a
    rw [hgmap]
    exact square_colon hr a
  · refine sup_le (gradedIdeal_mono B (sup_le le_sup_left ?_))
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · exact ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton'.mpr ⟨D, (pow_two D).symm⟩)).trans le_sup_right
    · rw [mem_gradedIdeal_of_grade hg, hgmap]
      exact (le_sup_right : Ideal.span {D} ≤ sectionIdeal P D) (Ideal.mem_span_singleton_self _)
theorem diagonal_add (B : Family) (s t : Grade) :
    diagonalExponents B (s + t : Grade) = diagonalExponents B s + diagonalExponents B t := by
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    let v (i : Fin 5) (j : Fin (s i)) := u i (Fin.castAdd (t i) j)
    let w (i : Fin 5) (j : Fin (t i)) := u i (Fin.natAdd (s i) j)
    refine ⟨∑ i, ∑ j, v i j, ⟨v, fun i j => hu i _, rfl⟩,
      ∑ i, ∑ j, w i j, ⟨w, fun i j => hu i _, rfl⟩, ?_⟩
    simp only [v, w, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Fin.sum_univ_add (u i)).symm)
  · rintro ⟨a, ⟨v, hv, rfl⟩, b, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun i => Fin.append (v i) (w i), ?_, ?_⟩
    · intro i
      exact Fin.addCases (fun j => by simpa only [Fin.append_left] using hv i j)
        (fun j => by simpa only [Fin.append_right] using hw i j)
    · change (∑ i, ∑ j, v i j) + (∑ i, ∑ j, w i j) =
          ∑ i, ∑ j : Fin (s i + t i), Fin.append (v i) (w i) j
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Fin.append_left, Fin.append_right] using
        (Fin.sum_univ_add (Fin.append (v i) (w i))).symm
private theorem diagonal_zero (B : Family) : diagonalExponents B (0 : Grade) = 0 := by
  ext m
  rw [Set.mem_zero]
  constructor
  · rintro ⟨u, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun _ j => j.elim0, fun _ j => j.elim0, by simp⟩
theorem diagonal_nsmul (B : Family) (t : Grade) (n : ℕ) :
    diagonalExponents B (n • t : Grade) = n • diagonalExponents B t := by
  induction n with
  | zero => simpa only [zero_smul] using diagonal_zero B
  | succ n ih => simp only [succ_nsmul, diagonal_add, ih]
private theorem zero_mem_diagonal (B : Family) (h0 : ∀ i, 0 ∈ B i) (t : Grade) : 0 ∈ diagonalExponents B t :=
  ⟨fun _ _ => 0, fun i _ => h0 i, by simp⟩
theorem generator_mem_diagonal {B : Family} (h0 : ∀ i, 0 ∈ B i) (v : Generator B) :
    v.2.val ∈ diagonalExponents B (slotWeight (slot B) v) := by
  classical
  let a (i : Fin 5) : Exponent := if i = v.1 then v.2.val else 0
  refine ⟨fun i _ => a i, ?_, ?_⟩
  · intro i _
    by_cases h : i = v.1
    · subst i
      simpa only [a, ite_eq_left rfl] using v.2.property
    · simpa only [a, ite_eq_right h] using h0 i
  · symm
    calc
      (∑ i, ∑ _j : Fin (slotWeight (slot B) v i), a i) =
          ∑ i, (slotWeight (slot B) v i) • a i :=
        Finset.sum_congr rfl fun i _ => Fin.sum_const _ _
      _ = v.2.val := by
        change (∑ i, (Finsupp.single v.1 (1 : ℕ) i) • a i) = _
        refine (Finset.sum_eq_single v.1 ?_ ?_).trans ?_
        · intro i _ h
          simp [a, h]
        · simp
        · simp [a]
private theorem tagged_monomial (B : Family) (d : Generator B →₀ ℕ) (c : GeoField) :
    taggedMap B (monomial d c) =
      monomial (Finsupp.weight (fun v : Generator B => v.2.val) d) c := by
  rw [taggedMap, aeval_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [monomial_pow, one_pow, ← monomial_sum_one, algebraMap_eq, C_mul_monomial, mul_one]
private theorem tagged_exponent_mem (B : Family) (h0 : ∀ i, 0 ∈ B i) (d : Generator B →₀ ℕ) :
    Finsupp.weight (fun v : Generator B => v.2.val) d ∈
      diagonalExponents B (Finsupp.weight (slotWeight (slot B)) d) := by
  induction d using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using zero_mem_diagonal B h0 (0 : Grade)
  | add a b ha hb => simpa only [map_add, diagonal_add] using Set.add_mem_add ha hb
  | single v n =>
      have hmem : n • v.2.val ∈ n • diagonalExponents B (slotWeight (slot B) v) := by
        induction n with
        | zero => simp
        | succ n ih =>
            simpa only [succ_nsmul] using Set.add_mem_add ih (generator_mem_diagonal h0 v)
      simpa only [Finsupp.weight_single, diagonal_nsmul] using hmem
private theorem tagged_lift {B : Family} {g : Grade} {m : Exponent}
    (hm : m ∈ diagonalExponents B g) :
    ∃ a : SlotRing B, a ∈ piece (slot B) g ∧ taggedMap B a = monomial m 1 := by
  classical
  obtain ⟨u, hu, rfl⟩ := hm
  let v (i : Fin 5) (j : Fin (g i)) : Generator B := ⟨i, ⟨u i j, hu i j⟩⟩
  let d : Generator B →₀ ℕ := ∑ i, ∑ j, Finsupp.single (v i j) 1
  have hg : Finsupp.weight (slotWeight (slot B)) d = g := by
    simp only [d, map_sum, Finsupp.weight_single, one_smul, slotWeight, slot, v, Fin.sum_const]
    ext i
    rw [Finsupp.finsetSum_apply]
    simp [unitGrade, Finsupp.single_apply]
  refine ⟨monomial d 1, isWeightedHomogeneous_monomial _ _ _ hg, ?_⟩
  simp only [tagged_monomial, d, map_sum, Finsupp.weight_single, one_smul, v]
private theorem tagged_image (B : Family) (h0 : ∀ i, 0 ∈ B i) (g : Grade) :
    (piece (slot B) g).map (taggedMap B).toLinearMap =
      restrictSupport GeoField (diagonalExponents B g) := by
  apply le_antisymm
  · have hpiece : piece (slot B) g =
        restrictSupport GeoField {d | Finsupp.weight (slotWeight (slot B)) d = g} :=
      weightedHomogeneousSubmodule_eq_finsupp_supported _ _ _
    rw [Submodule.map_le_iff_le_comap, hpiece, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    change taggedMap B (monomial d 1) ∈ restrictSupport GeoField (diagonalExponents B g)
    rw [tagged_monomial, monomial_mem_restrictSupport]
    exact Or.inl ((show Finsupp.weight (slotWeight (slot B)) d = g from hd) ▸
      tagged_exponent_mem B h0 d)
  · rw [restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨a, ha, heq⟩ := tagged_lift hm
    exact ⟨a, ha, heq⟩
open K1_13_6_2_4_1_2 (affine_image quotient_image_finrank)

theorem diagonal_hilbert (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (t : Grade) (n : ℕ) :
    gradedHilbert (slot B) (gradedIdeal B P) (n • t) =
      affineHilbertFunction (diagonalIdeal B P t) n := by
  let S := diagonalExponents B t
  change Module.finrank GeoField
      ((piece (slot B) (n • t)).map (Ideal.Quotient.mkₐ GeoField (gradedIdeal B P)).toLinearMap) =
    Module.finrank GeoField
      ((restrictTotalDegree S GeoField n).map
        (Ideal.Quotient.mkₐ GeoField (diagonalIdeal B P t)).toLinearMap)
  have hle : gradedIdeal B P ≤ P.comap (taggedMap B) :=
    Ideal.toIdeal_homogeneousCore_le (piece (slot B)) _
  have hgraded := quotient_image_finrank (piece (slot B) (n • t)) (gradedIdeal B P) P
    (taggedMap B) hle (fun _ ha => (mem_gradedIdeal_of_grade ha).mpr)
  have haffine := quotient_image_finrank (restrictTotalDegree S GeoField n) (diagonalIdeal B P t) P
    (monomialMap GeoField S) le_rfl (fun _ _ h => h)
  rw [hgraded, haffine, tagged_image B h0 (n • t), affine_image S (zero_mem_diagonal B h0 t) n,
    diagonal_nsmul]
theorem line_of_diagonal_agreement (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) {p : Form}
    (hp : Represents p (fun t => gradedHilbert (slot B) (gradedIdeal B P) t))
    (t : Grade) (ht : ∀ j, 0 < t j)
    (hdiag : ∀ N, gradedHilbert (slot B) (gradedIdeal B P) (N • t) =
      affineHilbertFunction (diagonalIdeal B P t) N) :
    line t p = affineHilbertPolynomial (diagonalIdeal B P t) := by
  obtain ⟨N₀, hN₀⟩ := hp
  refine eq_affineHilbertPolynomial_of_eval_eq (N₀ := N₀) fun N hN => ?_
  rw [line_eval, hN₀ _ (fun j => hN.trans (Nat.le_mul_of_pos_right N (ht j)))]
  exact congrArg (fun n : ℕ => (n : ℚ)) (hdiag N)
theorem diagonal_degree_le (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (t : Grade) {d : ℕ}
    (hd : DimLE P d) : (affineHilbertPolynomial (diagonalIdeal B P t)).natDegree ≤ d := by
  let f := monomialMap GeoField (diagonalExponents B t)
  let φ := Ideal.quotientMapₐ P f le_rfl
  exact (natDegree_affineHilbertPolynomial_le_of_injective φ Ideal.quotientMap_injective).trans
    (K1_13_6_2_4_2.hilbert_degree_le hd)
theorem gradedIdeal_degree_le (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) {d : ℕ} (hd : DimLE P d)
    {p : Form} (hp : Represents p (fun t => gradedHilbert (slot B) (gradedIdeal B P) t))
    (hdiag : ∀ t : Grade, (∀ j, 0 < t j) → ∀ N,
      gradedHilbert (slot B) (gradedIdeal B P) (N • t) =
        affineHilbertFunction (diagonalIdeal B P t) N) :
    p.totalDegree ≤ d := by
  apply totalDegree_le_of_lines
  intro t ht
  rw [line_of_diagonal_agreement B P hp t ht (hdiag t ht)]
  exact diagonal_degree_le B P t hd
theorem mixedDegree_eq (B : Family) [∀ i, Finite (B i)] (P : Ideal GeoJets5) (I : Finset (Fin 5)) {p : Form}
    (hp : Represents p (fun t => gradedHilbert (slot B) (gradedIdeal B P) t))
    (hdiag : ∀ t : Grade, (∀ j, 0 < t j) → ∀ N,
      gradedHilbert (slot B) (gradedIdeal B P) (N • t) =
        affineHilbertFunction (diagonalIdeal B P t) N) :
    mixedDegree B P I = p.coeff (squarefree I) / (2 : ℚ) ^ I.card := by
  unfold mixedDegree
  rw [← cube_extract I p]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  have ht (j : Fin 5) : 0 < positiveDiagonal J j := by
    rw [positiveDiagonal_apply]
    split <;> decide
  have he := line_of_diagonal_agreement B P hp (positiveDiagonal J) ht
    (hdiag (positiveDiagonal J) ht)
  rw [he]
  rfl
private theorem top_coeff_mono {p q : Form} {a : Grade}
    (hp : p.totalDegree ≤ a.degree) (hq : q.totalDegree ≤ a.degree)
    (h : TopNonnegative (p - q)) : q.coeff a ≤ p.coeff a := by
  have hd : (p - q).totalDegree ≤ a.degree :=
    (totalDegree_sub p q).trans (max_le hp hq)
  exact sub_nonneg.mp (by simpa only [coeff_sub] using h a hd)
theorem properCut (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (i : Fin 5)
    (hi : i ∉ I) (hdim : DimLE P (I.card + 1)) (D : GeoJets5)
    (hD : ∀ m ∈ D.support, m ∈ B i) (hD₂ : ∀ m ∈ (D ^ 2).support, m ∈ B i)
    (hreg : IsLeftRegular (Ideal.Quotient.mk P D)) :
    mixedDegree B (sectionIdeal P D) I ≤ mixedDegree B P (insert i I) := by
  let hcounts := K1_13_6_2_4_1_1.proof
  have hdiag (Q : Ideal GeoJets5) (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    diagonal_hilbert B h0 Q t n
  let P₁ := sectionIdeal P D
  let P₂ := sectionIdeal P (D ^ 2)
  obtain ⟨f, g, hf, hg, hcf, hle₁, hcg, hle₂⟩ := exists_regular_lifts B P i D hD hD₂ hreg
  obtain ⟨hhom₁, hex₁⟩ := homogeneous_cut_exact (slot B) (gradedIdeal B P)
    (gradedIdeal_homogeneous B P) i f hf
  obtain ⟨hhom₂, hex₂⟩ := homogeneous_cut_exact (slot B) (gradedIdeal B P₂)
    (gradedIdeal_homogeneous B P₂) i g hg
  rw [hcf] at hex₁
  rw [hcg] at hex₂
  obtain ⟨p, _, hp, _, _⟩ := forms_of_counts hcounts (Generator B) (slot B) (gradedIdeal B P) (gradedIdeal B P)
    (gradedIdeal_homogeneous B P) (gradedIdeal_homogeneous B P) le_rfl
  obtain ⟨q, p₂, hq, hp₂, hpos₂⟩ := forms_of_counts hcounts (Generator B) (slot B)
    (gradedIdeal B P ⊔ Ideal.span {f}) (gradedIdeal B P₂) hhom₁
    (gradedIdeal_homogeneous B P₂) hle₁
  obtain ⟨r, p₁, hr, hp₁, hpos₁⟩ := forms_of_counts hcounts (Generator B) (slot B)
    (gradedIdeal B P₂ ⊔ Ideal.span {g}) (gradedIdeal B P₁) hhom₂
    (gradedIdeal_homogeneous B P₁) hle₂
  have hqeq : q = backwardDiff i p := eq_sub_previous i hq hp hp hex₁
  have hreq : r = p₂ - previous i p₁ := eq_sub_previous i hr hp₂ hp₁ hex₂
  have hreg₂ : IsLeftRegular (Ideal.Quotient.mk P (D ^ 2)) := by
    rw [map_pow]
    exact IsLeftRegular.pow 2 hreg
  have hdp := gradedIdeal_degree_le B P hdim hp (hdiag P)
  have hdp₁ := gradedIdeal_degree_le B P₁ (dim_le_after_section hreg hdim) hp₁ (hdiag P₁)
  have hdp₂ := gradedIdeal_degree_le B P₂ (dim_le_after_section hreg₂ hdim) hp₂ (hdiag P₂)
  have hdq : q.totalDegree ≤ I.card := by
    rw [hqeq]
    exact backwardDiff_degree_le i hdp
  have hdr : r.totalDegree ≤ I.card := by
    rw [hreq]
    exact (totalDegree_sub _ _).trans (max_le hdp₂ (previous_degree_le i hdp₁))
  have hdeg := squarefree_degree I
  have hm₂ := top_coeff_mono (hdq.trans_eq hdeg.symm) (hdp₂.trans_eq hdeg.symm) hpos₂
  have hm₁ := top_coeff_mono (hdr.trans_eq hdeg.symm) (hdp₁.trans_eq hdeg.symm) hpos₁
  rw [hqeq, backwardDiff_coeff_squarefree i hi hdp] at hm₂
  rw [hreq, coeff_sub, previous_coeff i (squarefree I) (hdp₁.trans_eq hdeg.symm)] at hm₁
  have hscaled : 2 * p₁.coeff (squarefree I) ≤ p.coeff (squarefree (insert i I)) := by
    linarith only [hm₁, hm₂]
  rw [mixedDegree_eq B P₁ I hp₁ (hdiag P₁), mixedDegree_eq B P (insert i I) hp (hdiag P)]
  rw [Finset.card_insert_of_notMem hi, pow_succ]
  refine (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) I.card)
    (mul_pos (pow_pos (by norm_num : (0 : ℚ) < 2) I.card) (by norm_num))).mpr ?_
  convert mul_le_mul_of_nonneg_right hscaled
    (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) I.card) using 1; ring
theorem diagonal_surjective {B : Family} (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i) {t : Grade}
    (ht : ∀ i, 0 < t i) : Function.Surjective (monomialMap GeoField (diagonalExponents B t)) := by
  classical
  apply monomialMap_surjective
  intro v
  obtain ⟨i, hi⟩ := hcoords v
  let j₀ : Fin (t i) := ⟨0, ht i⟩
  let u (k : Fin 5) (j : Fin (t k)) : Exponent :=
    if h : k = i then if h ▸ j = j₀ then Finsupp.single v 1 else 0 else 0
  refine ⟨u, ?_, ?_⟩
  · intro k j
    by_cases hk : k = i
    · subst k
      by_cases hj : j = j₀
      · simpa [u, hj] using hi
      · simpa [u, hj] using h0 i
    · simpa [u, hk] using h0 k
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j₀]
      · simp [u]
      · intro j _ hj
        simp [u, hj]
      · simp
    · intro k _ hk
      simp [u, hk]
    · simp


theorem mixedDegree_nonneg (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (hdim : DimLE P I.card) :
    0 ≤ mixedDegree B P I := by
  have htop : (⊤ : Ideal (SlotRing B)).IsHomogeneous (piece (slot B)) := by
    intro _ _ _
    trivial
  obtain ⟨p, q, hp, hq, hpos⟩ := forms_of_counts K1_13_6_2_4_1_1.proof
    (Generator B) (slot B) (gradedIdeal B P) ⊤ (gradedIdeal_homogeneous B P) htop le_top
  have hq0 : q = 0 := by
    obtain ⟨N, hN⟩ := hq
    apply K1_13_6_2_4_1.eq_of_grid (N := N)
    intro t ht
    rw [hN t ht]
    have hmap : (piece (slot B) t).map
        (Ideal.Quotient.mkₐ GeoField (⊤ : Ideal (SlotRing B))).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨a, _, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by trivial)
    simp [gradedHilbert, hmap]
  have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) := diagonal_hilbert B h0 P t n
  have hd := gradedIdeal_degree_le B P hdim hp hdiag
  rw [hq0, sub_zero] at hpos
  rw [mixedDegree_eq B P I hp hdiag]
  exact div_nonneg (hpos _ (hd.trans_eq (squarefree_degree I).symm)) (by positivity)

open K1_13_6_2_4_2 (dim_mono local_step weight weight_eq length_top)

private theorem mixed_step {B : Family} [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i) {I : Finset (Fin 5)}
    {J Q : Ideal GeoJets5} (hJ : DimLE J I.card) {a : GeoJets5}
    (ha : ∀ x, x * a ∈ J ↔ x ∈ Q) :
    mixedDegree B J I = mixedDegree B (sectionIdeal J a) I + mixedDegree B Q I := by
  classical
  have hdiag (U : Finset (Fin 5)) :
      let f := monomialMap GeoField (diagonalExponents B (positiveDiagonal U))
      (affineHilbertPolynomial (J.comap f)).coeff I.card =
        (affineHilbertPolynomial ((sectionIdeal J a).comap f)).coeff I.card +
          (affineHilbertPolynomial (Q.comap f)).coeff I.card := by
    let t := positiveDiagonal U
    have ht : ∀ i, 0 < t i := fun i => by rw [positiveDiagonal_apply]; split <;> decide
    let f := monomialMap GeoField (diagonalExponents B t)
    have hf : Function.Surjective f := diagonal_surjective h0 hcoords ht
    obtain ⟨A, hA⟩ := hf a
    change (affineHilbertPolynomial (J.comap f)).coeff I.card =
      (affineHilbertPolynomial ((sectionIdeal J a).comap f)).coeff I.card +
        (affineHilbertPolynomial (Q.comap f)).coeff I.card
    have hsection : (sectionIdeal J a).comap f = J.comap f ⊔ Ideal.span {A} := by
      have hk : J.comap f ⊔ Ideal.span {A} =
          (J.comap f ⊔ Ideal.span {A}) ⊔ Ideal.comap f ⊥ :=
        (sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)).symm
      calc
        (sectionIdeal J a).comap f = ((J.comap f ⊔ Ideal.span {A}).map f).comap f := by
          rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span,
            Set.image_singleton, hA, sectionIdeal]
        _ = J.comap f ⊔ Ideal.span {A} :=
          (Ideal.comap_map_of_surjective f hf _).trans hk.symm
    have hAann (x : MvPolynomial (diagonalExponents B t) GeoField) :
        x * A ∈ J.comap f ↔ x ∈ Q.comap f := by
      simp only [Ideal.mem_comap, map_mul, hA, ha]
    have hd := diagonal_degree_le B J t hJ
    have hlow := K1_13_7_6_1.hilbertCoeff_step
      (J := J.comap f) (K := J.comap f ⊔ Ideal.span {A})
      le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self A)) hAann hd
    rw [hsection]
    exact le_antisymm (K1_13_6_2_4_2_1.proof _ _ A hAann _ hd) hlow
  unfold mixedDegree
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  rw [hdiag U, mul_add]
private theorem cycleBudget {B : Family} [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    {H : Ideal GeoJets5} {I : Finset (Fin 5)} (hH : DimLE H I.card)
    {ι : Type} (S : Finset ι) {C : ι → Ideal GeoJets5}
    (hinj : Set.InjOn C (S : Set ι)) (hp : ∀ a ∈ S, H.IsMinimalPrime (C a))
    (J : Ideal GeoJets5) (hHJ : H ≤ J) :
    (∀ a (ha : a ∈ S), LengthAt J (C a) (hp a ha).isPrime ≠ ⊤) ∧
      (∑ a ∈ S, (weight J (C a) : ℚ) * mixedDegree B (C a) I) ≤ mixedDegree B J I := by
  classical
  let D (P : Ideal GeoJets5) := mixedDegree B P I
  change _ ∧ (∑ a ∈ S, (weight J (C a) : ℚ) * D (C a)) ≤ D J
  revert hHJ
  induction J using WellFounded.induction (wellFounded_gt (α := Ideal GeoJets5)) with
  | h J ih =>
    intro hHJ
    by_cases hJ : J = ⊤
    · subst J
      have hz (a : ι) (ha : a ∈ S) : LengthAt ⊤ (C a) (hp a ha).isPrime = 0 :=
        length_top _ (hp a ha).isPrime
      constructor
      · intro a ha
        simp [hz a ha]
      · have hs : (∑ a ∈ S, (weight ⊤ (C a) : ℚ) * D (C a)) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          simp [weight_eq (hp a ha).isPrime, hz a ha]
        rw [hs]
        simp [D, mixedDegree, affineHilbertPolynomial_top]
    obtain ⟨a, Q, haJ, hQ, hann⟩ := K1_13_7_6_1.exists_prime_factor hJ
    let K := sectionIdeal J a
    have hJK : J ≤ K := le_sup_left
    have haK : a ∈ K := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    have hlt : J < K := lt_of_le_of_ne hJK fun he => haJ (he ▸ haK)
    have hHQ : H ≤ Q := fun x hx => (hann x).mp (J.mul_mem_right _ (hHJ hx))
    obtain ⟨hfinK, hboundK⟩ := ih K hlt (hHJ.trans hJK)
    have hstep (i : ι) (hi : i ∈ S) :
        LengthAt J (C i) (hp i hi).isPrime =
          (if Q = C i then 1 else 0) + LengthAt K (C i) (hp i hi).isPrime :=
      local_step hHJ hQ hann (hp i hi)
    have hDQ : 0 ≤ D Q := mixedDegree_nonneg B h0 Q I (dim_mono hHQ hH)
    have hweight (i : ι) (hi : i ∈ S) :
        (weight J (C i) : ℚ) = (weight K (C i) : ℚ) + (if Q = C i then 1 else 0) := by
      rw [weight_eq (hp i hi).isPrime, weight_eq (J := K) (hp i hi).isPrime, hstep i hi]
      split_ifs with hEq
      · rw [ENat.toNat_add (by simp) (hfinK i hi)]
        simp [add_comm]
      · simp
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hstep i hi]
      have hfinite : (if Q = C i then 1 else 0 : ℕ∞) ≠ ⊤ := by
        split_ifs <;> simp
      exact WithTop.add_ne_top.mpr ⟨hfinite, hfinK i hi⟩
    · have hindicator : (∑ i ∈ S, if Q = C i then D Q else 0) ≤ D Q := by
        by_cases hex : ∃ i ∈ S, Q = C i
        · obtain ⟨i, hi, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left he]
          intro j hj hji
          exact ite_eq_right fun hjQ => hji (hinj hj hi (hjQ.symm.trans he))
        · rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩))]
          exact hDQ
      calc
        _ = (∑ i ∈ S, (weight K (C i) : ℚ) * D (C i)) +
            (∑ i ∈ S, if Q = C i then D Q else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hweight i hi, add_mul]
          split_ifs with he
          · rw [← he, one_mul]
          · rw [zero_mul]
        _ ≤ D K + D Q := add_le_add hboundK hindicator
        _ = D J := (mixed_step h0 hcoords (dim_mono hHJ hH) hann).symm
theorem cycleComparison (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    (J : Ideal GeoJets5) (I : Finset (Fin 5)) (hJ : DimLE J I.card)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι))
    (h : ∀ a ∈ S, ∃ h : J.IsMinimalPrime (C a), (w a : ℕ∞) ≤ LengthAt J (C a) h.isPrime) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree B (C a) I) ≤ mixedDegree B J I := by
  have hp (a : ι) (ha : a ∈ S) : J.IsMinimalPrime (C a) := Exists.choose (h a ha)
  obtain ⟨hfin, hbudget⟩ := cycleBudget h0 hcoords hJ S hinj hp J le_rfl
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) hbudget
  have hlen : (w a : ℕ∞) ≤ LengthAt J (C a) (hp a ha).isPrime := Exists.choose_spec (h a ha)
  have hw : w a ≤ weight J (C a) := by
    rw [weight_eq (hp a ha).isPrime]
    exact ENat.toNat_le_toNat hlen (hfin a ha)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (mixedDegree_nonneg B h0 (C a) I (dim_mono (hp a ha).le hJ))

theorem divisorBound (B : Family) [∀ i, Finite (B i)] (h0 : ∀ i, 0 ∈ B i)
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ B i)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (i : Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim P (I.card + 1))
    (D : GeoJets5) (hD : ∀ m ∈ D.support, m ∈ B i)
    (hD₂ : ∀ m ∈ (D ^ 2).support, m ∈ B i) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component P D (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree B (C a) I) ≤ mixedDegree B P (insert i I) := by
  let := hP
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
  have hdle : DimLE P (I.card + 1) := le_of_eq hd
  exact (cycleComparison B h0 hcoords (sectionIdeal P D) I (dim_le_after_section hr hdle)
    S C w hinj (fun a ha => ⟨(hcomp a ha).minimal, (hcomp a ha).length_le⟩)).trans
    (properCut B h0 P I i hi hdle D hD hD₂ hr)

end

end Low48BentCycle

end Merged_Low48BentCycle

end ZMerged_Low48BentCycle

end

-- merged module: Low48BentCycleCap
section
set_option Elab.async true

-- merged module Low48Price
section Merged_Low48Price

set_option Elab.async true
namespace Low48Price
noncomputable section
open P3 (I K node)
open K1_13 (Geom extend Row Shape shape Fits InBox Contact chart liftedChart mixed32 ceilDiv atJet
  OnFactor FatEligible OrderAt indexDegree)
open scoped BigOperators Polynomial







abbrev BentCap := Shape × ℕ



def bentIntegral (B J T H : ℤ) : ℤ :=
  -576 * H ^ 5 + 160 * T ^ 2 * H ^ 3 - 480 * T ^ 3 * H ^ 2 + 540 * T ^ 4 * H
  + 960 * J * H ^ 4 - 320 * J * T * H ^ 3 + 960 * J * T ^ 2 * H ^ 2 - 1200 * J * T ^ 3 * H
  - 480 * J ^ 2 * H ^ 3 - 480 * J ^ 2 * T * H ^ 2 + 840 * J ^ 2 * T ^ 2 * H
  + 240 * J ^ 3 * H ^ 2 - 240 * J ^ 3 * T * H - 960 * B * H ^ 4 + 640 * B * T * H ^ 3
  - 1440 * B * T ^ 2 * H ^ 2 + 1440 * B * T ^ 3 * H + 640 * B * J * H ^ 3
  + 960 * B * J * T * H ^ 2 - 1440 * B * J * T ^ 2 * H - 480 * B * J ^ 2 * H ^ 2
  + 480 * B * J ^ 2 * T * H

def addBent (p q : BentCap) : BentCap := (p.1.plus q.1, p.2 + q.2)

def ambientMix (caps : List BentCap) : ℕ :=
  (caps.sublists.foldl (fun acc boxes =>
    let s := boxes.foldl addBent (⟨0,0,0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) *
      bentIntegral s.1.b s.1.j s.1.t s.2) 0).toNat






end
end Low48Price

end Merged_Low48Price

-- merged module Low48BentCycleCap
section Merged_Low48BentCycleCap

set_option autoImplicit false
set_option Elab.async true

namespace Low48BentCycle

noncomputable section

open Low48BentLattice
open K1_13 (Shape InBox Row shape)
open K1_13_6 (GeoField toGeneric)
open K1_13_6_2 (GeoJets5)

open Low48BentSupport (graph lifted)
open K1_13_6_2_4 (Exponent oldEmbedding old_section_box box5_iff)
open K1_13_6_2_4_1 (Grade unitGrade positiveDiagonal)
open MvPolynomial
open scoped Pointwise

def rawFamily (caps : Fin 5 → Cap) : Family := fun i => {m | Allowed (caps i) m}

def capFamily (caps : Fin 5 → Cap) : Family := fun i => latticePoints (caps i)

instance (caps : Fin 5 → Cap) (i : Fin 5) : Finite (capFamily caps i) :=
  inferInstanceAs (Finite (latticePoints (caps i)))


open Low48BentCycle (generator_mem_diagonal)

theorem diagonal_unit (B : Family) (h0 : ∀ i, 0 ∈ B i) (i : Fin 5) :
    diagonalExponents B (unitGrade i) = B i := by
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hi : unitGrade i i = 1 := by simp [unitGrade]
    let j : Fin (unitGrade i i) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · exact hu i j
    · intro k _ hk
      exfalso
      apply hk
      exact Fin.ext (by omega : k.val = j.val)
    · simp
    · intro k _ hk
      have hkill : unitGrade i k = 0 := by simp [unitGrade, hk]
      have : IsEmpty (Fin (unitGrade i k)) := by rw [hkill]; infer_instance
      simp
    · simp
  · intro hm
    exact generator_mem_diagonal h0 (⟨i, ⟨m, hm⟩⟩ : Generator B)

theorem grade_sum (t : Grade) : (∑ i : Fin 5, t i • unitGrade i) = t := by
  ext i
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [unitGrade]
  · intro j _ hj
    simp [unitGrade, Ne.symm hj]
  · simp

theorem diagonal_sum (B : Family) (s : Finset (Fin 5)) (t : Fin 5 → Grade) :
    diagonalExponents B (∑ i ∈ s, t i) = ∑ i ∈ s, diagonalExponents B (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (diagonal_nsmul B 0 0).trans (zero_smul _ _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, diagonal_add, ih]

def capSum (caps : Fin 5 → Cap) (t : Grade) : Cap :=
  Sum Finset.univ (fun i => Scale (t i) (caps i))

theorem chamber_capSum (caps : Fin 5 → Cap) (h : ∀ i, Chamber (caps i)) (t : Grade) :
    Chamber (capSum caps t) :=
  chamber_sum _ _ (fun i _ => chamber_scale (h i) (t i))

theorem diagonal_cap (caps : Fin 5 → Cap) (h : ∀ i, Chamber (caps i)) (t : Grade) :
    diagonalExponents (capFamily caps) t = latticePoints (capSum caps t) := by
  have h0 (i : Fin 5) : 0 ∈ capFamily caps i := zero_mem (caps i)
  calc
    diagonalExponents (capFamily caps) t =
        ∑ i : Fin 5, diagonalExponents (capFamily caps) (t i • unitGrade i) := by
      conv_lhs => rw [← grade_sum t]
      exact diagonal_sum _ _ _
    _ = ∑ i : Fin 5, latticePoints (Scale (t i) (caps i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diagonal_nsmul, diagonal_unit _ h0]
      exact lattice_scale _ (h i) _
    _ = _ := lattice_sum _ _ (fun i _ => chamber_scale (h i) (t i))

theorem coeff_congr (S T : Set Exponent) [Finite S] [Finite T] (h : S = T) :
    (affineHilbertPolynomial (Ideal.comap (monomialMap GeoField S) ⊥)).coeff 5 =
      (affineHilbertPolynomial (Ideal.comap (monomialMap GeoField T) ⊥)).coeff 5 := by
  subst T
  rfl

theorem ambient_cap (caps : Fin 5 → Cap) (h : ∀ i, Chamber (caps i)) (v : Cap → ℚ)
    (hv : ∀ a, Chamber a →
      (affineHilbertPolynomial (Ideal.comap (monomialMap GeoField (latticePoints a)) ⊥)).coeff 5 =
        v a) :
    32 * mixedDegree (capFamily caps) ⊥ Finset.univ =
      ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        v (capSum caps (positiveDiagonal J)) := by
  unfold mixedDegree
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show (2 : ℚ) ^ 5 = 32 by norm_num, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [coeff_congr _ _ (diagonal_cap caps h _), hv _ (chamber_capSum caps h _)]

















theorem old_section {q : Shape} {F : Row 4} (h : InBox (shape F) q) :
    Low48BentSupport.Box (q, 0) (oldEmbedding (toGeneric F)) := by
  intro m hm
  have hb := (box5_iff (a := (q, 0))).mp (old_section_box h) m hm
  simp only [K1_13_6_2_4.Allowed, Fin.sum_univ_four] at hb
  have h0 : m 4 = 0 := Nat.eq_zero_of_le_zero hb.2.2.2
  change m 0 + m 1 + m 2 + m 3 ≤ q.b ∧
    0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 ≤ q.j ∧ m 3 ≤ q.t ∧ m 4 ≤ 0 at hb
  simpa [Allowed, h0] using hb

end

end Low48BentCycle

end Merged_Low48BentCycleCap

end
