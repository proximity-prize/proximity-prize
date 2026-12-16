import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

attribute [local irreducible] Ndom

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem total {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<447200)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let k := spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l := -spatialDegree (nativeShiftedQuotient s q r)
    let pole : ℤ := A.secondPhiPoleDegree B
    let i : ℤ := (D.n0+D.n1:ℕ)
    let a : ℤ := (D.gj 2).natDegree
    let d := spatialDegree B.next
    let o := spatialDegree A.layer.next
    let b : ℤ := D.n1
    let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y : ℤ := A.layer.den.natDegree
    let u : ℤ := max B.num.natDegree B.den.natDegree
    (A.P≠0 → 0 ≤ 6*k-4*l-2*pole+a+11*d-4*o-z+28*i-6*b+3*spatialDegree A.P) ∧
    (A.P=0 →
      (0 ≤ 15*k-20*pole+3*a+6*d+2*o-z+50*i-2*b ∧
       0 ≤ 9*k-12*pole+2*a+6*d+30*i-2*b) ∧
      ∃ t : Route, routeBounds t k l pole a d o z i b y
        (t.cap (NativeAlphaData.bound4 D s-2097152) (u-y)) 0 ((B6407H16Total.nativeExceptional D:ℤ)+D.n3)) := by
  obtain ⟨t,v,v₂,hv⟩ :
    ∃ (t : Route) (v v₂ : G), A.P=0 → v≠0 ∧ v₂≠0 ∧
      spatialDegree v ≤ t.cap (NativeAlphaData.bound4 D s-2097152)
        ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) ∧
      spatialDegree v₂ ≤ 0 ∧
      ∀ x : L,
        let o := ord x (ext A.layer.next)
        let l := -ord x (ext (nativeShiftedQuotient s q r))
        let a := ord x (ext (planeMap (D.gj 2)))
        let g := ord x (ext (planeMap A.G))
        let z := ord x (ext (planeMap B.den))
        let H := ord x (ext (nativeDeterminantValue p q r))
        let θ := ord x (ext (planeMap q))
        ∃ J W : ℤ, 2*J=o-l+2*z-2*a ∧ 2*W=H-2*a ∧
          t.point (g-z) J W (ord x (ext R)) (ord x (ext T))
            (θ+ord x (ext T)-a) (θ+ord x (ext R)-a-g+z) (ord x v) (ord x v₂) := by
    by_cases hp : A.P=0
    · obtain ⟨t,v,v₂,pr⟩ := normalized A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm hp
      exact ⟨t,v,v₂,fun _ => pr⟩
    · exact ⟨.even,1,1,fun h => False.elim (hp h)⟩
  let k := nativeDeterminantValue p q r
  let u := nativeShiftedQuotient s q r
  let a := planeMap (D.gj 2)
  let Φ := ext (A.secondPhi B)
  let pΦ := (ratModel Φ).denom.roots.toFinset
  let S₁ := support (ext k)∪support (ext u)
  let S₂ := support (ext B.next)∪(support (ext A.P)∪support (ext a))
  let lead := ((D.gj 2).map jK).roots.toFinset
  let S₃ := (pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support (ext A.layer.next))
  let den := planeMap B.den
  let S₄ := support (ext den)∪(support v∪support v₂)
  let set := (S₁∪S₂)∪(S₃∪S₄)
  have ck : support (ext k)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu : support (ext u)⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf : support (ext B.next)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp : support (ext A.P)⊆set := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca : support (ext a)⊆set := Finset.subset_union_right.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃ : S₃⊆set := Finset.subset_union_left.trans Finset.subset_union_right
  have c₄ : S₄⊆set := Finset.subset_union_right.trans Finset.subset_union_right
  have cd : support (ext den)⊆set := Finset.subset_union_left.trans c₄
  have cv : support v⊆set := Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have cv₂ : support v₂⊆set := Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄)
  have ct : pΦ⊆set := Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc : alphaThreeSites D⊆set := Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃)
  have co : orderOneSites D∪lead⊆set := Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃)
  have cl : support (ext A.layer.next)⊆set := Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃)
  have ks := sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us := sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu
  have fs := sum_extension B.next B.next_ne set cf
  have ts := sum_neg_ord_eq_denom_degree Φ set ct
  have three := sum_three_credit D cap set cc
  have slots := sum_allowance_le D set
  have point (x : L) := site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x
  have asum := sum_extension a (nz _ D.g2_ne_zero) set ca
  have asum' : (∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ) := by
    dsimp only [a] at asum
    rw [spatialDegree_algebraMap] at asum
    exact asum
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x : L) := ord x (ext a)%2
  have osum : (∑ x∈set,odd x)=z := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
      (Finset.subset_union_right.trans co)
    unfold z
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,a]
    rw [extended_polynomial_order]; omega
  let b := orderOneCredit D
  have bs : (∑ x∈set,b x)=(D.n1:ℤ) := sum_one_credit D set (Finset.subset_union_left.trans co)
  have ls := sum_extension A.layer.next A.layer.next_ne _ cl
  let pole (x : L) := ((-ord x Φ).toNat:ℤ)
  have zs : (∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ) := by
    dsimp only [pole]
    rw [← Nat.cast_sum,ts]
    rfl
  have pn (x : L) : pole x=max 0 (-ord x Φ) := by dsimp only [pole]; omega
  let val (x : L) := ord x (ext k)-4*alphaThreeCredit D x
  have vs : (∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ) := by
    dsimp only [val]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  refine ⟨?_,?_⟩
  · intro Pn
    have ps := sum_extension A.P Pn _ cp
    have row (x : L) (_ : x∈set) :
        0 ≤ 6*val x-4*(-ord x (ext u))-2*pole x+ord x (ext a)+11*ord x (ext B.next)-
          4*ord x (ext A.layer.next)-odd x+28*squarePolarAllowance D x-6*b x+3*ord x (ext A.P) := by
      rw [pn]
      exact (point x).1 Pn
    have total := Finset.sum_nonneg row
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ps] at total
    change 0 ≤ 6*(spatialDegree k-4*(D.n3:ℤ))-4*(-spatialDegree u)-2*(A.secondPhiPoleDegree B:ℤ)+
      ((D.gj 2).natDegree:ℤ)+11*spatialDegree B.next-4*spatialDegree A.layer.next-z+
      28*((D.n0+D.n1:ℕ):ℤ)-6*(D.n1:ℤ)+3*spatialDegree A.P
    linarith only [total,slots]
  · intro hp
    constructor
    · constructor
      · have row (x : L) (_ : x∈set) :
            0 ≤ 15*val x-20*pole x+3*ord x (ext a)+6*ord x (ext B.next)+
              2*ord x (ext A.layer.next)-odd x+50*squarePolarAllowance D x-2*b x := by
          rw [pn]
          exact ((point x).2 hp).1.1
        have total := Finset.sum_nonneg row
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          vs,zs,asum',fs,ls,osum,bs] at total
        change 0 ≤ 15*(spatialDegree k-4*(D.n3:ℤ))-20*(A.secondPhiPoleDegree B:ℤ)+
          3*((D.gj 2).natDegree:ℤ)+6*spatialDegree B.next+2*spatialDegree A.layer.next-
          z+50*((D.n0+D.n1:ℕ):ℤ)-2*(D.n1:ℤ)
        linarith only [total,slots]
      · have row (x : L) (_ : x∈set) :
            0 ≤ 9*val x-12*pole x+2*ord x (ext a)+6*ord x (ext B.next)+
              30*squarePolarAllowance D x-2*b x := by
          rw [pn]
          exact ((point x).2 hp).1.2
        have total := Finset.sum_nonneg row
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          vs,zs,asum',fs,bs] at total
        change 0 ≤ 9*(spatialDegree k-4*(D.n3:ℤ))-12*(A.secondPhiPoleDegree B:ℤ)+
          2*((D.gj 2).natDegree:ℤ)+6*spatialDegree B.next+
          30*((D.n0+D.n1:ℕ):ℤ)-2*(D.n1:ℤ)
        linarith only [total,slots]
    · refine ⟨t,?_⟩
      obtain ⟨_,_,bound,bound₂,vpoint⟩ := hv hp
      have dv : (∑ x∈set,ord x v) = spatialDegree v :=
        sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
      have dv₂ : (∑ x∈set,ord x v₂) = spatialDegree v₂ :=
        sum_ord_eq_intDegree v₂ set (Finset.subset_union_left.trans cv₂) (Finset.subset_union_right.trans cv₂)
      have ds : (∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ) := by
        have hs := sum_extension den (nz _ B.den_ne) set cd
        dsimp only [den] at hs
        rw [spatialDegree_algebraMap,(A.second_phi_cross_zero B hp Φn).1] at hs
        exact hs
      have row (x : L) (_ : x∈set) :
          routeBounds t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
            (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x)
            (ord x (ext den)) (ord x v) (ord x v₂) (exCredit37 D x+alphaThreeCredit D x) := by
        obtain ⟨J,W,je,we,pt⟩ := vpoint x
        rw [pn]
        exact ((point x).2 hp).2 t _ _ J W je we pt
      have ex := exSum37 D set
      cases t with
      | even =>
        dsimp only [routeBounds]
        have t1 := Finset.sum_nonneg (fun x hx => (row x hx).1)
        have t2 := Finset.sum_nonneg (fun x hx => (row x hx).2.1)
        have t3 := Finset.sum_nonneg (fun x hx => (row x hx).2.2.1)
        have t4 := Finset.sum_nonneg (fun x hx => (row x hx).2.2.2)
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
          ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,three] at t1 t2 t3 t4
        refine ⟨?_,?_,?_,?_⟩
        · change 0 ≤ 33*(spatialDegree k-4*(D.n3:ℤ))-(-spatialDegree u)-42*(A.secondPhiPoleDegree B:ℤ)+
            8*((D.gj 2).natDegree:ℤ)+13*spatialDegree B.next-3*z+105*((D.n0+D.n1:ℕ):ℤ)+
            ((B6407H16Total.nativeExceptional D:ℤ)+D.n3)
          linarith only [t1,slots,ex]
        · change 0 ≤ 9*(spatialDegree k-4*(D.n3:ℤ))-12*(A.secondPhiPoleDegree B:ℤ)+
            2*((D.gj 2).natDegree:ℤ)+4*spatialDegree B.next+28*((D.n0+D.n1:ℕ):ℤ)
          linarith only [t2,slots]
        · change 0 ≤ 3*(spatialDegree k-4*(D.n3:ℤ))-4*(A.secondPhiPoleDegree B:ℤ)+
            2*((D.gj 2).natDegree:ℤ)+4*spatialDegree B.next-4*z+12*((D.n0+D.n1:ℕ):ℤ)
          linarith only [t3,slots]
        · change 0 ≤ 21*(spatialDegree k-4*(D.n3:ℤ))-28*(A.secondPhiPoleDegree B:ℤ)+
            10*((D.gj 2).natDegree:ℤ)+12*spatialDegree B.next-16*z+76*((D.n0+D.n1:ℕ):ℤ)+
            8*((B6407H16Total.nativeExceptional D:ℤ)+D.n3)
          linarith only [t4,slots,ex]
      | product =>
        dsimp only [routeBounds,Route.cap] at bound ⊢
        have t1 := Finset.sum_nonneg (fun x hx => (row x hx).1)
        have t2 := Finset.sum_nonneg (fun x hx => (row x hx).2)
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
          ← Finset.mul_sum,vs,zs,asum',fs,osum,bs,dv] at t1 t2
        refine ⟨?_,?_⟩
        · change 0 ≤ 234*(spatialDegree k-4*(D.n3:ℤ))-260*(A.secondPhiPoleDegree B:ℤ)+
            72*((D.gj 2).natDegree:ℤ)+104*spatialDegree B.next-36*z+780*((D.n0+D.n1:ℕ):ℤ)-
            36*(D.n1:ℤ)+26*((NativeAlphaData.bound4 D s-2097152)/2)
          linarith only [t1,slots,bound]
        · change 0 ≤ 3*(spatialDegree k-4*(D.n3:ℤ))-2*(A.secondPhiPoleDegree B:ℤ)+
            ((D.gj 2).natDegree:ℤ)-z+10*((D.n0+D.n1:ℕ):ℤ)+
            ((NativeAlphaData.bound4 D s-2097152)/2)
          linarith only [t2,slots,bound]
      | quotientFlat =>
        dsimp only [routeBounds,Route.cap] at bound ⊢
        have t1 := Finset.sum_nonneg (fun x hx => (row x hx).1)
        have t2 := Finset.sum_nonneg (fun x hx => (row x hx).2.1)
        have t3 := Finset.sum_nonneg (fun x hx => (row x hx).2.2)
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
          ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv] at t1 t2 t3
        refine ⟨?_,?_,?_⟩
        · change 0 ≤ 109*(spatialDegree k-4*(D.n3:ℤ))-6*(-spatialDegree u)-146*(A.secondPhiPoleDegree B:ℤ)+
            34*((D.gj 2).natDegree:ℤ)+68*spatialDegree B.next+9*spatialDegree A.layer.next-
            19*z+403*((D.n0+D.n1:ℕ):ℤ)-40*(D.n1:ℤ)+76*(A.layer.den.natDegree:ℤ)+
            38*((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree)
          linarith only [t1,slots,bound]
        · change 0 ≤ (spatialDegree k-4*(D.n3:ℤ))-2*(A.secondPhiPoleDegree B:ℤ)+
            ((D.gj 2).natDegree:ℤ)+2*spatialDegree B.next-z+6*((D.n0+D.n1:ℕ):ℤ)-
            2*(D.n1:ℤ)+4*(A.layer.den.natDegree:ℤ)+
            2*((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree)
          linarith only [t2,slots,bound]
        · change 0 ≤ 2*(spatialDegree k-4*(D.n3:ℤ))-8*(-spatialDegree u)+12*(A.secondPhiPoleDegree B:ℤ)+
            ((D.gj 2).natDegree:ℤ)+4*spatialDegree B.next-8*spatialDegree A.layer.next+
            z+12*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)+8*(A.layer.den.natDegree:ℤ)+
            4*((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree)
          linarith only [t3,slots,bound]
      | quotientLog =>
        dsimp only [routeBounds,Route.cap] at bound ⊢
        have t1 := Finset.sum_nonneg (fun x hx => (row x hx).1)
        have t2 := Finset.sum_nonneg (fun x hx => (row x hx).2.1)
        have t3 := Finset.sum_nonneg (fun x hx => (row x hx).2.2)
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
          ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv,dv₂] at t1 t2 t3
        refine ⟨?_,?_,?_⟩
        · change 0 ≤ 109*(spatialDegree k-4*(D.n3:ℤ))-6*(-spatialDegree u)-146*(A.secondPhiPoleDegree B:ℤ)+
            34*((D.gj 2).natDegree:ℤ)+68*spatialDegree B.next+9*spatialDegree A.layer.next-
            19*z+403*((D.n0+D.n1:ℕ):ℤ)-40*(D.n1:ℤ)+76*(A.layer.den.natDegree:ℤ)+
            38*((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree)
          linarith only [t1,slots,bound]
        · change 0 ≤ (spatialDegree k-4*(D.n3:ℤ))-2*(A.secondPhiPoleDegree B:ℤ)+
            ((D.gj 2).natDegree:ℤ)+2*spatialDegree B.next-z+6*((D.n0+D.n1:ℕ):ℤ)-
            2*(D.n1:ℤ)+4*(A.layer.den.natDegree:ℤ)+
            2*((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree)
          linarith only [t2,slots,bound]
        · change 0 ≤ 14*(spatialDegree k-4*(D.n3:ℤ))-6*(-spatialDegree u)-8*(A.secondPhiPoleDegree B:ℤ)+
            3*((D.gj 2).natDegree:ℤ)+4*spatialDegree B.next-2*spatialDegree A.layer.next-
            z+50*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)+2*0
          linarith only [t3,slots,bound₂]
      | logarithm =>
        dsimp only [routeBounds,Route.cap] at bound ⊢
        have t1 := Finset.sum_nonneg (fun x hx => row x hx)
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
          ← Finset.mul_sum,vs,us,fs,bs,ds,dv] at t1
        change 0 ≤ (spatialDegree k-4*(D.n3:ℤ))-(-spatialDegree u)+spatialDegree B.next+
          5*((D.n0+D.n1:ℕ):ℤ)-(D.n1:ℤ)+(A.layer.den.natDegree:ℤ)+0
        linarith only [t1,slots,bound]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
