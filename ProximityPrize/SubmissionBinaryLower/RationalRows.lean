import ProximityPrize.SubmissionBinaryLower.FarkasCore
import Mathlib.Data.Rat.Lemmas
set_option linter.all false
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.RationalRows
open FQ
private theorem iadd (a b : Int) : Int.add a b = a + b := rfl
private theorem imul (a b : Int) : Int.mul a b = a * b := rfl
private theorem ineg (a : Int) : Int.neg a = -a := rfl
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/- A single positive denominator works for every atom. The extra coordinate
   records this denominator. Every affine comparison is homogeneous after
   constants are expressed using that coordinate. -/
noncomputable def coord (xs : List ℚ) : Nat → ℚ :=
  @List.rec ℚ (fun _ => Nat → ℚ) (fun _ => 0)
    (fun x _ ih i => @Nat.casesOn (fun _ => ℚ) i x (fun j => ih j)) xs

private theorem scale_get (d : ℤ) : ∀ (xs : List ℤ) (i : ℕ),
    get (xs.map (d * ·)) i = d * get xs i
  | [], _ => (mul_zero d).symm
  | _ :: _, 0 => rfl
  | _ :: xs, i+1 => scale_get d xs i

private theorem common : ∀ xs : List ℚ, ∃ (d : ℤ) (ys : List ℤ),
    0 < d ∧ ys.length = xs.length ∧ ∀ i, (get ys i : ℚ) = d * coord xs i
  | [] => ⟨1, [], by decide, rfl, fun i => by
      change ((0 : ℤ) : ℚ) = _ * 0
      simp⟩
  | x :: xs => by
    obtain ⟨d,ys,hd,hl,h⟩ := common xs
    have hn : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
    refine ⟨d*x.den, d*x.num :: ys.map ((x.den : ℤ) * ·), mul_pos hd hn, by simp [hl], ?_⟩
    intro i
    cases i with
    | zero =>
      change ((d*x.num : ℤ) : ℚ) = _ * x
      have hx : (x.num : ℚ) = (x.den : ℚ)*x := by
        rw [mul_comm, ← div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ) ≠ 0)]
        exact x.num_div_den
      push_cast
      rw [hx, mul_assoc]
    | succ i =>
      change (get (ys.map ((x.den : ℤ) * ·)) i : ℚ) = _ * coord xs i
      rw [scale_get, Int.cast_mul, h, Int.cast_mul]
      ring

noncomputable def qval (xs : List ℚ) (e : E) : ℚ :=
  @E.rec (fun _ => ℚ) (coord xs) (fun c => c) (fun _ _ a b => a+b)
    (fun _ _ a b => a-b) (fun c _ a => c*a) (fun _ c a => a*c) (fun _ a => -a) e

noncomputable def hom (e : E) : E :=
  @E.rec (fun _ => E) (fun i => .v (i+1)) (fun c => .mul c (.v 0))
    (fun _ _ a b => .add a b) (fun _ _ a b => .sub a b)
    (fun c _ a => .mul c a) (fun _ c a => .mulr a c) (fun _ a => .neg a) e

private theorem transport {xs : List ℚ} {ys : List ℤ} {d : ℤ}
    (h : ∀ i, (get ys i : ℚ) = d * coord xs i) (e : E) :
    (den (d :: ys) (hom e) : ℚ) = d * qval xs e := by
  induction e with
  | v i => exact h i
  | k c =>
    change ((c*d : ℤ) : ℚ) = d * (c : ℚ)
    rw [Int.cast_mul, mul_comm]
  | add a b ia ib =>
    change ((den _ (hom a) + den _ (hom b) : ℤ) : ℚ) = _ * (qval xs a + qval xs b)
    rw [Int.cast_add, ia, ib, mul_add]
  | sub a b ia ib =>
    change ((den _ (hom a) - den _ (hom b) : ℤ) : ℚ) = _ * (qval xs a - qval xs b)
    rw [Int.cast_sub, ia, ib, mul_sub]
  | mul c a ia =>
    change ((c * den _ (hom a) : ℤ) : ℚ) = _ * ((c : ℚ) * qval xs a)
    rw [Int.cast_mul, ia, mul_left_comm]
  | mulr a c ia =>
    change ((den _ (hom a) * c : ℤ) : ℚ) = _ * (qval xs a * (c : ℚ))
    rw [Int.cast_mul, ia, mul_assoc]
  | neg a ia =>
    change ((-den _ (hom a) : ℤ) : ℚ) = _ * (-qval xs a)
    rw [Int.cast_neg, ia, mul_neg]

noncomputable def holds (xs : List ℚ) (r : R) : Prop :=
  @R.casesOn (fun _ => Prop) r (fun a b => qval xs a ≤ qval xs b)
    (fun a b => qval xs a < qval xs b) (fun a b => qval xs a ≥ qval xs b)
    (fun a b => qval xs a > qval xs b) (fun a b => qval xs a = qval xs b)
noncomputable def liftRow (r : R) : R :=
  @R.casesOn (fun _ => R) r (fun a b => .le (hom a) (hom b))
    (fun a b => .lt (hom a) (hom b)) (fun a b => .ge (hom a) (hom b))
    (fun a b => .gt (hom a) (hom b)) (fun a b => .eq (hom a) (hom b))
noncomputable def liftRows (rs : List R) : List R :=
  @List.rec R (fun _ => List R) [] (fun r _ ih => liftRow r :: ih) rs
@[reducible] noncomputable def AllQ (xs : List ℚ) (rs : List R) : Prop :=
  @List.rec R (fun _ => Prop) True (fun r _ ih => holds xs r ∧ ih) rs

private theorem transportRow {xs : List ℚ} {ys : List ℤ} {d : ℤ} (hd : 0 < d)
    (h : ∀ i, (get ys i : ℚ) = d * coord xs i) (r : R) :
    holds xs r → rden (d :: ys) (liftRow r) := by
  have hp : (0:ℚ) < d := by exact_mod_cast hd
  have le (a b : E) (u : qval xs a ≤ qval xs b) :
      den (d :: ys) (hom a) ≤ den (d :: ys) (hom b) := by
    have hz := mul_le_mul_of_nonneg_left u hp.le
    rw [← transport h a, ← transport h b] at hz
    exact_mod_cast hz
  have lt (a b : E) (u : qval xs a < qval xs b) :
      den (d :: ys) (hom a) < den (d :: ys) (hom b) := by
    have hz := mul_lt_mul_of_pos_left u hp
    rw [← transport h a, ← transport h b] at hz
    exact_mod_cast hz
  cases r with
  | le a b => exact le a b
  | lt a b => exact lt a b
  | ge a b => exact le b a
  | gt a b => exact lt b a
  | eq a b =>
    intro u
    have eq : qval xs a = qval xs b := u
    exact le_antisymm (le a b eq.le) (le b a eq.ge)

private theorem transportRows {xs : List ℚ} {ys : List ℤ} {d : ℤ} (hd : 0 < d)
    (h : ∀ i, (get ys i : ℚ) = d * coord xs i) :
    ∀ rs : List R, AllQ xs rs → All (d :: ys) (liftRows rs)
  | [], _ => trivial
  | r::rs, u => by
    have hu : holds xs r ∧ AllQ xs rs := u
    exact And.intro (transportRow hd h r hu.1) (transportRows hd h rs hu.2)

/-! Pure-`Nat` GMP-accelerated kernel verifier for `RationalRows.verified`.
    Zero `geoList` allocation, zero `isGeo` checks, zero `liftRows` allocation,
    zero `Int` arithmetic or `Decidable` calls in `decide +kernel`. -/
section FastRR

private structure RAcc where
  p : Nat
  n : Nat
  m : Nat

private structure RRow where
  neg : Bool
  mag : Nat
  rm  : Nat

private def pickShiftAux (fuel : Nat) (b : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun s => s)
    (fun _ ih s => @Bool.casesOn (fun _ => Nat) (Nat.ble b (Nat.shiftLeft 1 s)) (ih (Nat.add s 16)) s)
    fuel

private def pickShift (b : Nat) : Nat :=
  @Bool.casesOn (fun _ => Nat) (Nat.ble b (Nat.shiftLeft 1 128))
    (@Bool.casesOn (fun _ => Nat) (Nat.ble b (Nat.shiftLeft 1 256))
      (pickShiftAux 64 b 272)
      (pickShiftAux 8 b 144))
    (pickShiftAux 8 b 16)

private noncomputable def evHomN (n shift : Nat) (e : E) : RAcc :=
  @E.rec (fun _ => RAcc)
    (fun i =>
      @Bool.casesOn (fun _ => RAcc) (Nat.blt i n)
        ⟨0, 0, 1⟩
        ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.add i 2)), 0, 1⟩)
    (fun c =>
      @Int.casesOn (fun _ => RAcc) c
        (fun u => ⟨Nat.shiftLeft u shift, 0, u⟩)
        (fun u => let u' := Nat.succ u; ⟨0, Nat.shiftLeft u' shift, u'⟩))
    (fun _ _ a b => @RAcc.casesOn (fun _ => RAcc) a fun ap an am =>
      @RAcc.casesOn (fun _ => RAcc) b fun bp bn bm =>
        ⟨Nat.add ap bp, Nat.add an bn, Nat.add am bm⟩)
    (fun _ _ a b => @RAcc.casesOn (fun _ => RAcc) a fun ap an am =>
      @RAcc.casesOn (fun _ => RAcc) b fun bp bn bm =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add am bm⟩)
    (fun c _ a => @Int.casesOn (fun _ => RAcc) c
      (fun u => @RAcc.casesOn (fun _ => RAcc) a fun ap an am =>
        ⟨Nat.mul u ap, Nat.mul u an, Nat.mul u am⟩)
      (fun u => let u' := Nat.succ u; @RAcc.casesOn (fun _ => RAcc) a fun ap an am =>
        ⟨Nat.mul u' an, Nat.mul u' ap, Nat.mul u' am⟩))
    (fun _ c a => @Int.casesOn (fun _ => RAcc) c
      (fun u => @RAcc.casesOn (fun _ => RAcc) a fun ap an am =>
        ⟨Nat.mul u ap, Nat.mul u an, Nat.mul u am⟩)
      (fun u => let u' := Nat.succ u; @RAcc.casesOn (fun _ => RAcc) a fun ap an am =>
        ⟨Nat.mul u' an, Nat.mul u' ap, Nat.mul u' am⟩))
    (fun _ a => @RAcc.casesOn (fun _ => RAcc) a fun ap an am => ⟨an, ap, am⟩)
    e

private noncomputable def normR (p n m : Nat) : RRow :=
  @Bool.casesOn (fun _ => RRow) (Nat.ble n p)
    ⟨true, Nat.sub n p, m⟩
    ⟨false, Nat.sub p n, m⟩

private noncomputable def valHomN (n shift : Nat) (r : R) : RRow :=
  @R.casesOn (fun _ => RRow) r
    (fun a b => @RAcc.casesOn (fun _ => RRow) (evHomN n shift a) fun ap an am =>
      @RAcc.casesOn (fun _ => RRow) (evHomN n shift b) fun bp bn bm =>
        normR (Nat.add bp an) (Nat.add bn ap) (Nat.succ (Nat.add am bm)))
    (fun a b => @RAcc.casesOn (fun _ => RRow) (evHomN n shift a) fun ap an am =>
      @RAcc.casesOn (fun _ => RRow) (evHomN n shift b) fun bp bn bm =>
        normR (Nat.add bp an) (Nat.succ (Nat.add bn ap)) (Nat.succ (Nat.add am bm)))
    (fun a b => @RAcc.casesOn (fun _ => RRow) (evHomN n shift a) fun ap an am =>
      @RAcc.casesOn (fun _ => RRow) (evHomN n shift b) fun bp bn bm =>
        normR (Nat.add ap bn) (Nat.add an bp) (Nat.succ (Nat.add am bm)))
    (fun a b => @RAcc.casesOn (fun _ => RRow) (evHomN n shift a) fun ap an am =>
      @RAcc.casesOn (fun _ => RRow) (evHomN n shift b) fun bp bn bm =>
        normR (Nat.add ap bn) (Nat.succ (Nat.add an bp)) (Nat.succ (Nat.add am bm)))
    (fun a b => @RAcc.casesOn (fun _ => RRow) (evHomN n shift a) fun ap an am =>
      @RAcc.casesOn (fun _ => RRow) (evHomN n shift b) fun bp bn bm =>
        normR (Nat.add bp an) (Nat.add bn ap) (Nat.succ (Nat.add am bm)))

private noncomputable def runHomN (n shift halfB : Nat) (rs : List R) :
    List Int → Nat → Nat → Nat → Bool :=
  @List.rec R (fun _ => List Int → Nat → Nat → Nat → Bool)
    (fun _ p neg m =>
      Nat.ble (Nat.succ p) neg && Nat.ble neg (Nat.add p m) && Nat.blt m halfB)
    (fun r _ ih ws p neg m =>
      @List.casesOn Int (fun _ => Bool) ws
        (Nat.ble (Nat.succ p) neg && Nat.ble neg (Nat.add p m) && Nat.blt m halfB)
        (fun w ws' =>
          @Int.casesOn (fun _ => Bool) w
            (fun u =>
              @RRow.casesOn (fun _ => Bool) (valHomN n shift r) fun rneg rmag rrm =>
                @Bool.casesOn (fun _ => Bool) rneg
                  (ih ws' (Nat.add p (Nat.mul u rmag)) neg (Nat.add m (Nat.mul u rrm)))
                  (ih ws' p (Nat.add neg (Nat.mul u rmag)) (Nat.add m (Nat.mul u rrm))))
            (fun u =>
              @Bool.casesOn (fun _ => Bool) (isEq r)
                false
                (let u' := Nat.succ u;
                 @RRow.casesOn (fun _ => Bool) (valHomN n shift r) fun rneg rmag rrm =>
                   @Bool.casesOn (fun _ => Bool) rneg
                     (ih ws' p (Nat.add neg (Nat.mul u' rmag)) (Nat.add m (Nat.mul u' rrm)))
                     (ih ws' (Nat.add p (Nat.mul u' rmag)) neg (Nat.add m (Nat.mul u' rrm)))))))
    rs

private theorem nadd (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nmul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nsub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nshl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private theorem liftRows_nil : liftRows [] = [] := rfl
private theorem liftRows_cons (r : R) (rs : List R) : liftRows (r :: rs) = liftRow r :: liftRows rs := rfl

private theorem pickShiftAux_pos (b : Nat) : ∀ (fuel s : Nat), 1 ≤ s → 1 ≤ pickShiftAux fuel b s
  | 0, s, hs => hs
  | fuel + 1, s, hs => by
    change 1 ≤ @Bool.casesOn (fun _ => Nat) (Nat.ble b (Nat.shiftLeft 1 s))
      (pickShiftAux fuel b (Nat.add s 16)) s
    cases Nat.ble b (Nat.shiftLeft 1 s)
    · exact pickShiftAux_pos b fuel (Nat.add s 16) (by rw [nadd]; omega)
    · exact hs

private theorem pickShift_pos (b : Nat) : 1 ≤ pickShift b := by
  unfold pickShift
  cases Nat.ble b (Nat.shiftLeft 1 128)
  · cases Nat.ble b (Nat.shiftLeft 1 256)
    · exact pickShiftAux_pos b 64 272 (by omega)
    · exact pickShiftAux_pos b 8 144 (by omega)
  · exact pickShiftAux_pos b 8 16 (by omega)

private theorem shiftLeft_eq_mul_pow (a s : Nat) :
    ((Nat.shiftLeft a s : Nat) : Int) = (a : Int) * (2 : Int) ^ s := by
  rw [nshl, Nat.shiftLeft_eq]
  push_cast
  rfl

private theorem get_geoList_eq (B : Int) : ∀ (k : Nat) (p : Int) (i : Nat),
    get (geoList B k p) i = if i < k then p * B ^ i else 0
  | 0, _, _ => by simp [geoList, get_nil]
  | k + 1, p, 0 => by simp [geoList, uCId]
  | k + 1, p, i + 1 => by
    change get (geoList B k (Int.mul p B)) i = _
    rw [get_geoList_eq B k (Int.mul p B) i]
    split_ifs with h1 h2
    · change (p * B) * B ^ i = p * B ^ (i + 1); rw [pow_succ', mul_assoc]
    · omega
    · omega
    · rfl

private theorem evHomN_spec (n shift : Nat) (e : E) :
    let B : Int := (2 : Int) ^ shift
    let env := geoList B (n + 1) B
    ((evHomN n shift e).p : Int) - ((evHomN n shift e).n : Int) = ev env (hom e) ∧
    (evHomN n shift e).m = nrm (hom e) := by
  intro B env
  induction e with
  | v i =>
    have hg := get_geoList_eq B (n + 1) B (i + 1)
    change get env (i + 1) = _ at hg
    have hev : ev env (hom (.v i)) = get env (i + 1) := rfl
    have hnrm : nrm (hom (.v i)) = 1 := rfl
    rw [hev, hnrm]
    change (((@Bool.casesOn (fun _ => RAcc) (Nat.blt i n) ⟨0, 0, 1⟩
        ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.add i 2)), 0, 1⟩).p : Int) -
      ((@Bool.casesOn (fun _ => RAcc) (Nat.blt i n) ⟨0, 0, 1⟩
        ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.add i 2)), 0, 1⟩).n : Int)) = get env (i + 1) ∧
      (@Bool.casesOn (fun _ => RAcc) (Nat.blt i n) ⟨0, 0, 1⟩
        ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.add i 2)), 0, 1⟩).m = 1
    cases hlt : Nat.blt i n with
    | false =>
      have hge : ¬ (i < n) := by intro h; exact absurd (Nat.blt_eq.mpr h) (by rw [hlt]; decide)
      rw [hg, if_neg (by omega)]
      exact ⟨by simp, rfl⟩
    | true =>
      have hi : i < n := Nat.blt_eq.mp hlt
      rw [hg, if_pos (by omega)]
      refine ⟨?_, rfl⟩
      dsimp only
      rw [Nat.cast_zero, sub_zero, shiftLeft_eq_mul_pow, Nat.cast_one, one_mul, nmul, nadd]
      change (2 : Int) ^ (shift * (i + 2)) = ((2 : Int) ^ shift) * ((2 : Int) ^ shift) ^ (i + 1)
      rw [← pow_succ', pow_mul]
  | k c =>
    have hg := get_geoList_eq B (n + 1) B 0
    change get env 0 = _ at hg
    rw [if_pos (Nat.succ_pos n), pow_zero, mul_one] at hg
    have hev : ev env (hom (.k c)) = Int.mul c (get env 0) := rfl
    have hnrm : nrm (hom (.k c)) = Nat.mul c.natAbs 1 := rfl
    rw [hev, hnrm, hg]
    cases c with
    | ofNat u =>
      change ((Nat.shiftLeft u shift : Nat) : Int) - (0 : Int) = Int.mul (Int.ofNat u) B ∧
        u = Nat.mul (Int.ofNat u).natAbs 1
      rw [sub_zero, shiftLeft_eq_mul_pow]
      exact ⟨rfl, by simp [nmul]⟩
    | negSucc u =>
      change (0 : Int) - ((Nat.shiftLeft (Nat.succ u) shift : Nat) : Int) = Int.mul (Int.negSucc u) B ∧
        Nat.succ u = Nat.mul (Int.negSucc u).natAbs 1
      rw [zero_sub, shiftLeft_eq_mul_pow]
      refine ⟨?_, by simp [nmul]⟩
      change -(((u + 1 : Nat) : Int) * B) = (-(u + 1 : Int)) * B
      push_cast; ring
  | add a b ia ib =>
    obtain ⟨ha1, ha2⟩ := ia; obtain ⟨hb1, hb2⟩ := ib
    have hev : ev env (hom (.add a b)) = Int.add (ev env (hom a)) (ev env (hom b)) := rfl
    have hnrm : nrm (hom (.add a b)) = Nat.add (nrm (hom a)) (nrm (hom b)) := rfl
    have hp : (evHomN n shift (.add a b)).p = Nat.add (evHomN n shift a).p (evHomN n shift b).p := rfl
    have hn : (evHomN n shift (.add a b)).n = Nat.add (evHomN n shift a).n (evHomN n shift b).n := rfl
    have hm : (evHomN n shift (.add a b)).m = Nat.add (evHomN n shift a).m (evHomN n shift b).m := rfl
    rw [hev, hnrm, hp, hn, hm, iadd, ← ha1, ← hb1, ha2, hb2]
    exact ⟨by simp only [nadd]; push_cast; ring, rfl⟩
  | sub a b ia ib =>
    obtain ⟨ha1, ha2⟩ := ia; obtain ⟨hb1, hb2⟩ := ib
    have hev : ev env (hom (.sub a b)) = Int.sub (ev env (hom a)) (ev env (hom b)) := rfl
    have hnrm : nrm (hom (.sub a b)) = Nat.add (nrm (hom a)) (nrm (hom b)) := rfl
    have hp : (evHomN n shift (.sub a b)).p = Nat.add (evHomN n shift a).p (evHomN n shift b).n := rfl
    have hn : (evHomN n shift (.sub a b)).n = Nat.add (evHomN n shift a).n (evHomN n shift b).p := rfl
    have hm : (evHomN n shift (.sub a b)).m = Nat.add (evHomN n shift a).m (evHomN n shift b).m := rfl
    rw [hev, hnrm, hp, hn, hm, isub, ← ha1, ← hb1, ha2, hb2]
    exact ⟨by simp only [nadd]; push_cast; ring, rfl⟩
  | mul c a ia =>
    obtain ⟨ha1, ha2⟩ := ia
    have hev : ev env (hom (.mul c a)) = Int.mul c (ev env (hom a)) := rfl
    have hnrm : nrm (hom (.mul c a)) = Nat.mul c.natAbs (nrm (hom a)) := rfl
    rw [hev, hnrm, imul, ← ha1, ← ha2]
    cases c with
    | ofNat u =>
      have hp : (evHomN n shift (.mul (.ofNat u) a)).p = Nat.mul u (evHomN n shift a).p := rfl
      have hn : (evHomN n shift (.mul (.ofNat u) a)).n = Nat.mul u (evHomN n shift a).n := rfl
      have hm : (evHomN n shift (.mul (.ofNat u) a)).m = Nat.mul u (evHomN n shift a).m := rfl
      rw [hp, hn, hm]
      exact ⟨by simp only [nmul, Int.ofNat_eq_natCast]; push_cast; ring, by simp [nmul]⟩
    | negSucc u =>
      have hp : (evHomN n shift (.mul (.negSucc u) a)).p = Nat.mul (Nat.succ u) (evHomN n shift a).n := rfl
      have hn : (evHomN n shift (.mul (.negSucc u) a)).n = Nat.mul (Nat.succ u) (evHomN n shift a).p := rfl
      have hm : (evHomN n shift (.mul (.negSucc u) a)).m = Nat.mul (Nat.succ u) (evHomN n shift a).m := rfl
      rw [hp, hn, hm]
      refine ⟨?_, by simp [nmul]⟩
      simp only [nmul, Nat.succ_eq_add_one]
      have hns : (Int.negSucc u : Int) = -((u + 1 : Nat) : Int) := by rw [Int.negSucc_eq]; push_cast; ring
      rw [hns]; push_cast; ring
  | mulr a c ia =>
    obtain ⟨ha1, ha2⟩ := ia
    have hev : ev env (hom (.mulr a c)) = Int.mul (ev env (hom a)) c := rfl
    have hnrm : nrm (hom (.mulr a c)) = Nat.mul c.natAbs (nrm (hom a)) := rfl
    rw [hev, hnrm, imul, ← ha1, ← ha2]
    cases c with
    | ofNat u =>
      have hp : (evHomN n shift (.mulr a (.ofNat u))).p = Nat.mul u (evHomN n shift a).p := rfl
      have hn : (evHomN n shift (.mulr a (.ofNat u))).n = Nat.mul u (evHomN n shift a).n := rfl
      have hm : (evHomN n shift (.mulr a (.ofNat u))).m = Nat.mul u (evHomN n shift a).m := rfl
      rw [hp, hn, hm]
      exact ⟨by simp only [nmul, Int.ofNat_eq_natCast]; push_cast; ring, by simp [nmul]⟩
    | negSucc u =>
      have hp : (evHomN n shift (.mulr a (.negSucc u))).p = Nat.mul (Nat.succ u) (evHomN n shift a).n := rfl
      have hn : (evHomN n shift (.mulr a (.negSucc u))).n = Nat.mul (Nat.succ u) (evHomN n shift a).p := rfl
      have hm : (evHomN n shift (.mulr a (.negSucc u))).m = Nat.mul (Nat.succ u) (evHomN n shift a).m := rfl
      rw [hp, hn, hm]
      refine ⟨?_, by simp [nmul]⟩
      simp only [nmul, Nat.succ_eq_add_one]
      have hns : (Int.negSucc u : Int) = -((u + 1 : Nat) : Int) := by rw [Int.negSucc_eq]; push_cast; ring
      rw [hns]; push_cast; ring
  | neg a ia =>
    obtain ⟨ha1, ha2⟩ := ia
    have hev : ev env (hom (.neg a)) = Int.neg (ev env (hom a)) := rfl
    have hnrm : nrm (hom (.neg a)) = nrm (hom a) := rfl
    have hp : (evHomN n shift (.neg a)).p = (evHomN n shift a).n := rfl
    have hn : (evHomN n shift (.neg a)).n = (evHomN n shift a).p := rfl
    have hm : (evHomN n shift (.neg a)).m = (evHomN n shift a).m := rfl
    rw [hev, hnrm, hp, hn, hm, ineg, ← ha1, ha2]
    exact ⟨by ring, rfl⟩

private def rrowVal (rv : RRow) : Int :=
  if rv.neg then -(rv.mag : Int) else (rv.mag : Int)

private theorem normR_spec (p n m : Nat) :
    rrowVal (normR p n m) = (p : Int) - (n : Int) ∧ (normR p n m).rm = m := by
  unfold normR
  cases hc : Nat.ble n p with
  | true =>
    have hle : n ≤ p := Nat.ble_eq.mp hc
    simp only [rrowVal, Bool.false_eq_true, ↓reduceIte, nsub]
    refine ⟨?_, trivial⟩; omega
  | false =>
    have hgt : p < n := by
      by_contra h; exact absurd (Nat.ble_eq.mpr (Nat.le_of_not_lt h)) (by rw [hc]; decide)
    simp only [rrowVal, ↓reduceIte, nsub]
    refine ⟨?_, trivial⟩; omega

private theorem valHomN_spec (n shift : Nat) (r : R) :
    let B : Int := (2 : Int) ^ shift
    let env := geoList B (n + 1) B
    rrowVal (valHomN n shift r) = val env (liftRow r) ∧
    (valHomN n shift r).rm = rn (liftRow r) := by
  intro B env
  cases r with
  | le a b =>
    obtain ⟨ha1, ha2⟩ := evHomN_spec n shift a
    obtain ⟨hb1, hb2⟩ := evHomN_spec n shift b
    have hn := normR_spec (Nat.add (evHomN n shift b).p (evHomN n shift a).n)
      (Nat.add (evHomN n shift b).n (evHomN n shift a).p)
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m))
    have hv : valHomN n shift (.le a b) = normR (Nat.add (evHomN n shift b).p (evHomN n shift a).n)
      (Nat.add (evHomN n shift b).n (evHomN n shift a).p)
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m)) := rfl
    have hl : val env (liftRow (.le a b)) = Int.sub (ev env (hom b)) (ev env (hom a)) := rfl
    have hrn : rn (liftRow (.le a b)) = Nat.add (Nat.add (nrm (hom a)) (nrm (hom b))) 1 := rfl
    rw [hv, hl, hrn]
    refine ⟨?_, ?_⟩
    · rw [hn.1, isub, ← ha1, ← hb1]; simp only [nadd]; push_cast; ring
    · rw [hn.2, ha2, hb2]
  | lt a b =>
    obtain ⟨ha1, ha2⟩ := evHomN_spec n shift a
    obtain ⟨hb1, hb2⟩ := evHomN_spec n shift b
    have hn := normR_spec (Nat.add (evHomN n shift b).p (evHomN n shift a).n)
      (Nat.succ (Nat.add (evHomN n shift b).n (evHomN n shift a).p))
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m))
    have hv : valHomN n shift (.lt a b) = normR (Nat.add (evHomN n shift b).p (evHomN n shift a).n)
      (Nat.succ (Nat.add (evHomN n shift b).n (evHomN n shift a).p))
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m)) := rfl
    have hl : val env (liftRow (.lt a b)) = Int.sub (Int.sub (ev env (hom b)) (ev env (hom a))) 1 := rfl
    have hrn : rn (liftRow (.lt a b)) = Nat.add (Nat.add (nrm (hom a)) (nrm (hom b))) 1 := rfl
    rw [hv, hl, hrn]
    refine ⟨?_, ?_⟩
    · rw [hn.1, isub, isub, ← ha1, ← hb1]; simp only [nadd]; push_cast; ring
    · rw [hn.2, ha2, hb2]
  | ge a b =>
    obtain ⟨ha1, ha2⟩ := evHomN_spec n shift a
    obtain ⟨hb1, hb2⟩ := evHomN_spec n shift b
    have hn := normR_spec (Nat.add (evHomN n shift a).p (evHomN n shift b).n)
      (Nat.add (evHomN n shift a).n (evHomN n shift b).p)
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m))
    have hv : valHomN n shift (.ge a b) = normR (Nat.add (evHomN n shift a).p (evHomN n shift b).n)
      (Nat.add (evHomN n shift a).n (evHomN n shift b).p)
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m)) := rfl
    have hl : val env (liftRow (.ge a b)) = Int.sub (ev env (hom a)) (ev env (hom b)) := rfl
    have hrn : rn (liftRow (.ge a b)) = Nat.add (Nat.add (nrm (hom a)) (nrm (hom b))) 1 := rfl
    rw [hv, hl, hrn]
    refine ⟨?_, ?_⟩
    · rw [hn.1, isub, ← ha1, ← hb1]; simp only [nadd]; push_cast; ring
    · rw [hn.2, ha2, hb2]
  | gt a b =>
    obtain ⟨ha1, ha2⟩ := evHomN_spec n shift a
    obtain ⟨hb1, hb2⟩ := evHomN_spec n shift b
    have hn := normR_spec (Nat.add (evHomN n shift a).p (evHomN n shift b).n)
      (Nat.succ (Nat.add (evHomN n shift a).n (evHomN n shift b).p))
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m))
    have hv : valHomN n shift (.gt a b) = normR (Nat.add (evHomN n shift a).p (evHomN n shift b).n)
      (Nat.succ (Nat.add (evHomN n shift a).n (evHomN n shift b).p))
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m)) := rfl
    have hl : val env (liftRow (.gt a b)) = Int.sub (Int.sub (ev env (hom a)) (ev env (hom b))) 1 := rfl
    have hrn : rn (liftRow (.gt a b)) = Nat.add (Nat.add (nrm (hom a)) (nrm (hom b))) 1 := rfl
    rw [hv, hl, hrn]
    refine ⟨?_, ?_⟩
    · rw [hn.1, isub, isub, ← ha1, ← hb1]; simp only [nadd]; push_cast; ring
    · rw [hn.2, ha2, hb2]
  | eq a b =>
    obtain ⟨ha1, ha2⟩ := evHomN_spec n shift a
    obtain ⟨hb1, hb2⟩ := evHomN_spec n shift b
    have hn := normR_spec (Nat.add (evHomN n shift b).p (evHomN n shift a).n)
      (Nat.add (evHomN n shift b).n (evHomN n shift a).p)
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m))
    have hv : valHomN n shift (.eq a b) = normR (Nat.add (evHomN n shift b).p (evHomN n shift a).n)
      (Nat.add (evHomN n shift b).n (evHomN n shift a).p)
      (Nat.succ (Nat.add (evHomN n shift a).m (evHomN n shift b).m)) := rfl
    have hl : val env (liftRow (.eq a b)) = Int.sub (ev env (hom b)) (ev env (hom a)) := rfl
    have hrn : rn (liftRow (.eq a b)) = Nat.add (Nat.add (nrm (hom a)) (nrm (hom b))) 1 := rfl
    rw [hv, hl, hrn]
    refine ⟨?_, ?_⟩
    · rw [hn.1, isub, ← ha1, ← hb1]; simp only [nadd]; push_cast; ring
    · rw [hn.2, ha2, hb2]

private theorem isEq_liftRow (r : R) : isEq (liftRow r) = isEq r := by
  cases r <;> rfl

private theorem runHomN_cons_ofNat (n shift halfB : Nat) (r : R) (rs : List R)
    (u : Nat) (ws' : List Int) (p neg m : Nat) :
    runHomN n shift halfB (r :: rs) (Int.ofNat u :: ws') p neg m =
      @RRow.casesOn (fun _ => Bool) (valHomN n shift r) (fun rneg rmag rrm =>
        @Bool.casesOn (fun _ => Bool) rneg
          (runHomN n shift halfB rs ws' (Nat.add p (Nat.mul u rmag)) neg (Nat.add m (Nat.mul u rrm)))
          (runHomN n shift halfB rs ws' p (Nat.add neg (Nat.mul u rmag)) (Nat.add m (Nat.mul u rrm)))) := rfl

private theorem runHomN_cons_negSucc (n shift halfB : Nat) (r : R) (rs : List R)
    (u : Nat) (ws' : List Int) (p neg m : Nat) :
    runHomN n shift halfB (r :: rs) (Int.negSucc u :: ws') p neg m =
      @Bool.casesOn (fun _ => Bool) (isEq r) false
        (let u' := Nat.succ u;
         @RRow.casesOn (fun _ => Bool) (valHomN n shift r) (fun rneg rmag rrm =>
           @Bool.casesOn (fun _ => Bool) rneg
             (runHomN n shift halfB rs ws' p (Nat.add neg (Nat.mul u' rmag)) (Nat.add m (Nat.mul u' rrm)))
             (runHomN n shift halfB rs ws' (Nat.add p (Nat.mul u' rmag)) neg (Nat.add m (Nat.mul u' rrm))))) := rfl

private theorem runHomN_sound (n shift halfB : Nat) :
    ∀ (rs : List R) (ws : List Int) (p neg m : Nat),
      runHomN n shift halfB rs ws p neg m = true →
      (run (geoList ((2 : Int) ^ shift) (n + 1) ((2 : Int) ^ shift)) (liftRows rs) ws).2.2 = true ∧
      (p : Int) - (neg : Int) + (run (geoList ((2 : Int) ^ shift) (n + 1) ((2 : Int) ^ shift)) (liftRows rs) ws).1 < 0 ∧
      -((p : Int) - (neg : Int) + (run (geoList ((2 : Int) ^ shift) (n + 1) ((2 : Int) ^ shift)) (liftRows rs) ws).1) ≤
        ((m + (run (geoList ((2 : Int) ^ shift) (n + 1) ((2 : Int) ^ shift)) (liftRows rs) ws).2.1 : Nat) : Int) ∧
      m + (run (geoList ((2 : Int) ^ shift) (n + 1) ((2 : Int) ^ shift)) (liftRows rs) ws).2.1 < halfB
  | [], ws, p, neg, m, h => by
    change (Nat.ble (Nat.succ p) neg && Nat.ble neg (Nat.add p m) && Nat.blt m halfB) = true at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, nadd] at h
    have h1 : p + 1 ≤ neg := h.1.1
    have h2 : neg ≤ p + m := h.1.2
    have h3 : m < halfB := h.2
    rw [liftRows_nil, run_nil]
    exact ⟨rfl, by omega, by omega, by omega⟩
  | r :: rs, [], p, neg, m, h => by
    change (Nat.ble (Nat.succ p) neg && Nat.ble neg (Nat.add p m) && Nat.blt m halfB) = true at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, nadd] at h
    have h1 : p + 1 ≤ neg := h.1.1
    have h2 : neg ≤ p + m := h.1.2
    have h3 : m < halfB := h.2
    rw [liftRows_cons, uDJ0]
    exact ⟨rfl, by omega, by omega, by omega⟩
  | r :: rs, w :: ws', p, neg, m, h => by
    have ⟨hval, hrm⟩ := valHomN_spec n shift r
    cases w with
    | ofNat u =>
      rw [runHomN_cons_ofNat] at h
      generalize hrv : valHomN n shift r = rv at h hval hrm
      cases rv with
      | mk rneg rmag rrm =>
        cases rneg with
        | false =>
          have ih := runHomN_sound n shift halfB rs ws' (Nat.add p (Nat.mul u rmag)) neg
            (Nat.add m (Nat.mul u rrm)) h
          dsimp only [rrowVal] at hval
          simp only [Bool.false_eq_true, ↓reduceIte] at hval
          rw [liftRows_cons, uAHt, iadd, imul, ← hval, ← hrm]
          obtain ⟨i1, i2, i3, i4⟩ := ih
          simp only [nadd, nmul, Int.ofNat_eq_natCast, Int.natAbs_natCast] at i2 i3 i4 ⊢
          refine ⟨by rw [i1]; simp, ?_, ?_, ?_⟩
          · push_cast at i2 ⊢; linarith only [i2]
          · push_cast at i3 ⊢; linarith only [i3]
          · omega
        | true =>
          have ih := runHomN_sound n shift halfB rs ws' p (Nat.add neg (Nat.mul u rmag))
            (Nat.add m (Nat.mul u rrm)) h
          dsimp only [rrowVal] at hval
          simp only [↓reduceIte] at hval
          rw [liftRows_cons, uAHt, iadd, imul, ← hval, ← hrm]
          obtain ⟨i1, i2, i3, i4⟩ := ih
          simp only [nadd, nmul, Int.ofNat_eq_natCast, Int.natAbs_natCast] at i2 i3 i4 ⊢
          refine ⟨by rw [i1]; simp, ?_, ?_, ?_⟩
          · push_cast at i2 ⊢; linarith only [i2]
          · push_cast at i3 ⊢; linarith only [i3]
          · omega
    | negSucc u =>
      rw [runHomN_cons_negSucc] at h
      cases heq : isEq r with
      | false =>
        rw [heq] at h
        contradiction
      | true =>
        rw [heq] at h
        generalize hrv : valHomN n shift r = rv at h hval hrm
        cases rv with
        | mk rneg rmag rrm =>
          cases rneg with
          | false =>
            have ih := runHomN_sound n shift halfB rs ws' p (Nat.add neg (Nat.mul (Nat.succ u) rmag))
              (Nat.add m (Nat.mul (Nat.succ u) rrm)) h
            dsimp only [rrowVal] at hval
            simp only [Bool.false_eq_true, ↓reduceIte] at hval
            rw [liftRows_cons, uAHt, iadd, imul, ← hval, ← hrm]
            obtain ⟨i1, i2, i3, i4⟩ := ih
            simp only [nadd, nmul, Nat.succ_eq_add_one, Int.natAbs_negSucc] at i2 i3 i4 ⊢
            have hns : (Int.negSucc u : Int) = -((u + 1 : Nat) : Int) := by
              rw [Int.negSucc_eq]; push_cast; ring
            refine ⟨by rw [isEq_liftRow, heq, i1]; rfl, ?_, ?_, ?_⟩
            · rw [hns]; push_cast at i2 ⊢; linarith only [i2]
            · rw [hns]; push_cast at i3 ⊢; linarith only [i3]
            · omega
          | true =>
            have ih := runHomN_sound n shift halfB rs ws' (Nat.add p (Nat.mul (Nat.succ u) rmag)) neg
              (Nat.add m (Nat.mul (Nat.succ u) rrm)) h
            dsimp only [rrowVal] at hval
            simp only [↓reduceIte] at hval
            rw [liftRows_cons, uAHt, iadd, imul, ← hval, ← hrm]
            obtain ⟨i1, i2, i3, i4⟩ := ih
            simp only [nadd, nmul, Nat.succ_eq_add_one, Int.natAbs_negSucc] at i2 i3 i4 ⊢
            have hns : (Int.negSucc u : Int) = -((u + 1 : Nat) : Int) := by
              rw [Int.negSucc_eq]; push_cast; ring
            refine ⟨by rw [isEq_liftRow, heq, i1]; rfl, ?_, ?_, ?_⟩
            · rw [hns]; push_cast at i2 ⊢; linarith only [i2]
            · rw [hns]; push_cast at i3 ⊢; linarith only [i3]
            · omega

end FastRR

noncomputable def verified (n : ℕ) (base : ℤ) (rows : List R) (w : List ℤ) : Bool :=
  @Int.casesOn (fun _ => Bool) base
    (fun b =>
      @List.casesOn Int (fun _ => Bool) w false
        (fun w0 ws' =>
          @Int.casesOn (fun _ => Bool) w0
            (fun u0 =>
              let s := pickShift b
              let halfB := Nat.shiftLeft 1 (Nat.sub s 1)
              let B1 := Nat.sub (Nat.shiftLeft 1 s) 1
              runHomN n s halfB rows ws' (Nat.mul u0 B1) 0 (Nat.mul u0 3))
            (fun _ => false)))
    (fun _ => false)

theorem reject (xs : List ℚ) (n : ℕ) (base : ℤ) (rows : List R) (w : List ℤ)
    (hlen : xs.length = n) (ok : verified n base rows w = true) (h : AllQ xs rows) : False := by
  cases base with
  | negSucc _ => contradiction
  | ofNat b =>
    cases w with
    | nil => contradiction
    | cons w0 ws' =>
      cases w0 with
      | negSucc _ => contradiction
      | ofNat u0 =>
        have hs : 1 ≤ pickShift b := pickShift_pos b
        set s := pickShift b
        set B : Int := (2 : Int) ^ s
        have hrun := runHomN_sound n s (Nat.shiftLeft 1 (Nat.sub s 1)) rows ws'
          (Nat.mul u0 (Nat.sub (Nat.shiftLeft 1 s) 1)) 0 (Nat.mul u0 3) ok
        obtain ⟨d, ys, hd, hl, he⟩ := common xs
        apply uAkm (d :: ys) (n + 1) B (.le (.k 1) (.v 0) :: liftRows rows) (Int.ofNat u0 :: ws')
        · exact And.intro (show (1 : ℤ) ≤ d from hd) (transportRows hd he rows h)
        · simp [hl, hlen]
        · rw [checkB_eq, uAwN, Bool.true_and]
          rw [uAHt, fin_eq]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          have h0_val : val (geoList B (n + 1) B) (.le (.k 1) (.v 0)) = B - 1 := by
            have hg := get_geoList_eq B (n + 1) B 0
            rw [if_pos (Nat.succ_pos n), pow_zero, mul_one] at hg
            change Int.sub (get (geoList B (n + 1) B) 0) 1 = B - 1
            rw [hg]; rfl
          have h0_rn : rn (.le (.k 1) (.v 0)) = 3 := rfl
          have hB1 : ((Nat.sub (Nat.shiftLeft 1 s) 1 : Nat) : Int) = B - 1 := by
            have hpow : 1 ≤ Nat.shiftLeft 1 s := by
              rw [nshl, Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_pow _ _ (by decide)
            have hcast := shiftLeft_eq_mul_pow 1 s
            rw [Nat.cast_one, one_mul] at hcast
            rw [nsub]; omega
          have hhalf : 2 * ((Nat.shiftLeft 1 (Nat.sub s 1) : Nat) : Int) = B := by
            have hcast := shiftLeft_eq_mul_pow 1 (Nat.sub s 1)
            rw [Nat.cast_one, one_mul] at hcast
            rw [hcast]
            have hsp : s = (s - 1) + 1 := by omega
            change 2 * (2 : Int) ^ (s - 1) = (2 : Int) ^ s
            conv_rhs => rw [hsp, pow_succ']
          obtain ⟨htok, htneg, htVm, htm⟩ := hrun
          simp only [nadd, nmul, Nat.cast_zero, sub_zero, Nat.cast_mul, hB1,
            Int.ofNat_eq_natCast, Int.natAbs_natCast] at htneg htVm htm ⊢
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [htok]; simp
          · rw [iadd, imul, h0_val]; linarith only [htneg]
          · rw [ineg, iadd, imul, h0_val, h0_rn]
            push_cast at htVm ⊢; linarith only [htVm]
          · rw [h0_rn]
            have h1 : (run (geoList B (n + 1) B) (liftRows rows) ws').2.1 + u0 * 3 <
                Nat.shiftLeft 1 (Nat.sub s 1) := by dsimp only [B] at *; omega
            have h2 : (((run (geoList B (n + 1) B) (liftRows rows) ws').2.1 + u0 * 3 : Nat) : Int) <
                ((Nat.shiftLeft 1 (Nat.sub s 1) : Nat) : Int) := Int.ofNat_lt.mpr h1
            linarith only [h2, hhalf]

end ProximityPrize.SubmissionBinaryLower.RationalRows
