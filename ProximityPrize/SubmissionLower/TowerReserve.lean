import ProximityPrize.SubmissionLower.GridSums115
import ProximityPrize.SubmissionLower.TowerSeeds
set_option Elab.async false
set_option linter.all false

namespace Aster71.Bevel.Tilt
set_option maxHeartbeats 2400000
private def ln115 {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn x (f 0) (fun n => f n.succ)

private theorem ln115_eq {α : Type} (x : ℕ) (f : ℕ → α) : ln115 x f = f x := by
  cases x <;> rfl

private def mt115 (x y : ℕ) := if Nat.ble x y then x else y
private theorem mt115_eq (x y : ℕ) : mt115 x y = min x y := by
  simp only [mt115, Nat.ble_eq]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (Nat.le_of_not_ge ‹_›)).symm

private def mass115 (a w z p R L d n g : ℕ) :=
  ln115 (mt115 g p) fun h =>
  ln115 (mt115 R (Nat.sub w g)) fun s =>
  ln115 (mt115 (Nat.sub a g) (Nat.sub L (Nat.mul 2 g))) fun e =>
  ln115 (mt115 z (mt115 h (Nat.div s 2))) fun l =>
  ln115 (mt115 (Nat.add l 1) (Nat.sub (Nat.add s 1) h)) fun r =>
  ln115 (Nat.div (Nat.sub
    (Nat.add (Nat.add (Nat.mul (Nat.mul 2 (Nat.add h 1)) r) (Nat.mul r (Nat.sub r 1)))
      (Nat.mul (Nat.mul 2 (Nat.add s 1)) (Nat.sub (Nat.add l 1) r)))
    (Nat.mul (Nat.mul 2 l) (Nat.add l 1))) 2) fun m =>
  Nat.mul m (Nat.sub (Nat.mul (Nat.add e 1) (Nat.sub n (Nat.mul d g)))
    (Nat.mul d (Nat.div (Nat.mul (Nat.add e 1) e) 2)))

private theorem mass115_eq (a w z p R L d n g : ℕ) :
    mass115 a w z p R L d n g = massAt a w z p R L d n g := by
  simp only [mass115, ln115_eq, mt115_eq]
  rfl

private def tally115 (f : ℕ → ℕ) (s k : ℕ) : ℕ :=
  Nat.rec 0 (fun i v => Nat.add v (f (Nat.add s i))) k

private theorem tally115_eq (f : ℕ → ℕ) (s k : ℕ) :
    tally115 f s k = ∑ i ∈ Finset.Ico s (s + k), f i := by
  induction k with
  | zero => simp [tally115]
  | succ k ih =>
    change Nat.add (tally115 f s k) (f (Nat.add s k)) = _
    simp only [Nat.add_eq]
    rw [ih, ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right s k)]

private def segOk (a w z p R L d n i j : ℕ) : Bool :=
  Nat.blt i j && Nat.ble j (Nat.add w 1) &&
  ln115 (Nat.sub j 1) fun j1 =>
  Nat.ble j1 a && Nat.ble (Nat.mul 2 j1) L && Nat.ble (Nat.mul d a) n &&
  (Nat.ble j1 p || Nat.ble p i) &&
  (Nat.ble w (Nat.add R i) || Nat.ble (Nat.add R j1) w) &&
  (Nat.ble (Nat.add a j1) L || Nat.ble L (Nat.add a i)) &&
  ln115 (mt115 i p) fun hi =>
  ln115 (mt115 j1 p) fun hj =>
  ln115 (mt115 R (Nat.sub w i)) fun si =>
  ln115 (mt115 R (Nat.sub w j1)) fun sj =>
  let rCheck (lkind li lj : ℕ) : Bool :=
    Nat.ble (Nat.add si 1) hi ||
    (Nat.ble hj (Nat.add sj 1) &&
      if Nat.beq lkind 1 then
        Nat.ble hj (Nat.div (Nat.add sj 1) 2) || Nat.ble (Nat.div (Nat.add si 1) 2) hi
      else
        Nat.ble (Nat.add lj hj) sj || Nat.ble si (Nat.add li hi))
  if Nat.ble hj (Nat.div sj 2) then
    if Nat.ble hj z then rCheck 0 hi hj
    else if Nat.ble z hi then rCheck 2 z z
    else false
  else if Nat.ble (Nat.div si 2) hi then
    if Nat.ble (Nat.div si 2) z then rCheck 1 (Nat.div si 2) (Nat.div sj 2)
    else if Nat.ble z (Nat.div sj 2) then rCheck 2 z z
    else false
  else false

private theorem four_massAt_eq {a w z p R L d n g : ℕ} (hg : g ≤ a) (hn : d * a ≤ n) :
    let h := min g p
    let s := min R (w - g)
    let e := min (a - g) (L - 2 * g)
    let l := min z (min h (s / 2))
    let r := min (l + 1) (s + 1 - h)
    4 * (massAt a w z p R L d n g : ℤ) =
      (2 * ((h : ℤ) + 1) * r + (r : ℤ) * ((r : ℤ) - 1) +
        2 * ((s : ℤ) + 1) * ((l : ℤ) + 1 - r) - 2 * l * ((l : ℤ) + 1)) *
      (2 * ((e : ℤ) + 1) * ((n : ℤ) - d * g) - d * ((e : ℤ) + 1) * e) := by
  intro h s e l r
  have hm : 2 * (multiplicity z h s : ℤ) =
      2 * ((h : ℤ) + 1) * r + (r : ℤ) * ((r : ℤ) - 1) +
        2 * ((s : ℤ) + 1) * ((l : ℤ) + 1 - r) - 2 * l * ((l : ℤ) + 1) := by
    change 2 * (((2 * (h + 1) * r + r * (r - 1) + 2 * (s + 1) * (l + 1 - r) - 2 * l * (l + 1)) / 2 : ℕ) : ℤ) = _
    have hr : r ≤ l + 1 := min_le_left ..
    have hlh : l ≤ h := (min_le_right ..).trans (min_le_left ..)
    have hls : 2 * l ≤ s := by
      have : l ≤ s / 2 := (min_le_right ..).trans (min_le_right ..)
      omega
    have hle : 2 * l * (l + 1) ≤ 2 * (h + 1) * r + r * (r - 1) + 2 * (s + 1) * (l + 1 - r) := by
      have h1 : 2 * (l + 1) * r ≤ 2 * (h + 1) * r := Nat.mul_le_mul_right r (by omega)
      have h2 : 2 * (l + 1) * (l + 1 - r) ≤ 2 * (s + 1) * (l + 1 - r) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * (l + 1) * r + 2 * (l + 1) * (l + 1 - r) = 2 * (l + 1) * (l + 1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hr]
      have h4 : 2 * l * (l + 1) ≤ 2 * (l + 1) * (l + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self r
    have hrr : r * (r - 1) = 2 * k := by rw [hk]; omega
    have hdiv : 2 * ((2 * (h + 1) * r + r * (r - 1) + 2 * (s + 1) * (l + 1 - r) - 2 * l * (l + 1)) / 2) =
        2 * (h + 1) * r + r * (r - 1) + 2 * (s + 1) * (l + 1 - r) - 2 * l * (l + 1) := by
      rw [hrr]
      have hfac : 2 * (h + 1) * r + 2 * k + 2 * (s + 1) * (l + 1 - r) - 2 * l * (l + 1) =
          2 * ((h + 1) * r + k + (s + 1) * (l + 1 - r) - l * (l + 1)) := by
        generalize l + 1 - r = u
        rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      rw [hfac, Nat.mul_div_cancel_left _ (by decide)]
    have hrz : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
      cases r with
      | zero => simp
      | succ u => push_cast; ring
    have := congrArg (fun x : ℕ => (x : ℤ)) hdiv
    simp only [Nat.cast_mul, Nat.cast_ofNat] at this
    rw [this, Nat.cast_sub hle]
    push_cast [hr, hrz]
    ring
  have hw : 2 * (weight n d g e : ℤ) =
      2 * ((e : ℤ) + 1) * ((n : ℤ) - d * g) - d * ((e : ℤ) + 1) * e := by
    unfold weight
    have heg : e + g ≤ a := by
      have : e ≤ a - g := min_le_left ..
      omega
    have hdg : d * g ≤ n := (Nat.mul_le_mul_left d (by omega : g ≤ a)).trans hn
    have hdeg : d * (e + g) ≤ n := (Nat.mul_le_mul_left d heg).trans hn
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self e
    have hee : (e + 1) * e = 2 * k := by rw [Nat.mul_comm, hk]; omega
    have hdiv : (e + 1) * e / 2 = k := by rw [hee, Nat.mul_div_cancel_left _ (by decide)]
    have hle : d * k ≤ (e + 1) * (n - d * g) := by
      have h1 : d * e ≤ n - d * g := by rw [Nat.mul_add] at hdeg; omega
      have h2 : 2 * (d * k) = d * ((e + 1) * e) := by rw [hee]; ring
      have h3 : d * ((e + 1) * e) = (e + 1) * (d * e) := by ring
      have h4 : (e + 1) * (d * e) ≤ (e + 1) * (n - d * g) := Nat.mul_le_mul_left _ h1
      omega
    rw [hdiv, Nat.cast_sub hle]
    have hkz : (2 : ℤ) * (k : ℤ) = ((e : ℤ) + 1) * (e : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hee
      push_cast at this; linarith
    push_cast [hdg]
    linear_combination -((d : ℤ) * hkz)
  change 4 * ((multiplicity z h s * weight n d g e : ℕ) : ℤ) = _
  rw [Nat.cast_mul, show (4 : ℤ) * ((multiplicity z h s : ℤ) * (weight n d g e : ℤ)) =
    (2 * (multiplicity z h s : ℤ)) * (2 * (weight n d g e : ℤ)) by ring, hm, hw]

private theorem massFits {m n d : ℕ} {fg fh fs fe fl fr : ℕ → ℕ}
    (hg : Aster71.Swell.LinearOn m fg) (hh : Aster71.Swell.LinearOn m fh)
    (hs : Aster71.Swell.LinearOn m fs) (he : Aster71.Swell.LinearOn m fe)
    (hl : Aster71.Swell.LinearOn m fl) (hr : Aster71.Swell.LinearOn m fr) :
    Aster71.Swell.SeriesFit m 5 (fun k =>
      (2 * ((fh k : ℤ) + 1) * fr k + (fr k : ℤ) * ((fr k : ℤ) - 1) +
        2 * ((fs k : ℤ) + 1) * ((fl k : ℤ) + 1 - fr k) - 2 * fl k * ((fl k : ℤ) + 1)) *
      (2 * ((fe k : ℤ) + 1) * ((n : ℤ) - d * fg k) - d * ((fe k : ℤ) + 1) * fe k)) := by
  have G := hg.fits; have H := hh.fits; have S := hs.fits
  have E := he.fits; have L := hl.fits; have R := hr.fits
  have M1 := (((Aster71.Swell.fixed 2).mul (H.add (Aster71.Swell.fixed 1))).mul R).add (R.mul (R.sub (Aster71.Swell.fixed 1)))
  have M2 := ((Aster71.Swell.fixed 2).mul (S.add (Aster71.Swell.fixed 1))).mul ((L.add (Aster71.Swell.fixed 1)).sub R)
  have M3 := ((Aster71.Swell.fixed 2).mul L).mul (L.add (Aster71.Swell.fixed 1))
  have M := (M1.add M2).sub M3
  have W1 := ((Aster71.Swell.fixed 2).mul (E.add (Aster71.Swell.fixed 1))).mul ((Aster71.Swell.fixed n).sub ((Aster71.Swell.fixed d).mul G))
  have W2 := ((Aster71.Swell.fixed d).mul (E.add (Aster71.Swell.fixed 1))).mul E
  have W := W1.sub W2
  obtain ⟨q, hq, eq⟩ := M.mul W
  exact ⟨q, hq.trans (by decide), eq⟩

private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem mass_panel {a w z p R L d n i j : ℕ}
    (hok : segOk a w z p R L d n i j = true) :
    Aster71.Swell.fifthPanel (fun g => Int.ofNat (Nat.mul 4 (mass115 a w z p R L d n g))) i j =
      2880 * ∑ g ∈ Finset.Ico i j, (massAt a w z p R L d n g : ℤ) := by
  have heq : (fun g => Int.ofNat (Nat.mul 4 (mass115 a w z p R L d n g))) =
      (fun g => 4 * (massAt a w z p R L d n g : ℤ)) := by
    funext g; rw [mass115_eq]; rfl
  rw [heq]
  rw [show (2880 : ℤ) * ∑ g ∈ Finset.Ico i j, (massAt a w z p R L d n g : ℤ) =
      720 * ∑ g ∈ Finset.Ico i j, (4 * (massAt a w z p R L d n g : ℤ)) by
    rw [← Finset.mul_sum]; ring]
  apply Aster71.Swell.fifthPanel_eq
  intro rem hrem
  unfold segOk at hok
  simp only [ln115_eq, mt115_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq,
    Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hok
  obtain ⟨⟨hij, hjw⟩, ⟨⟨⟨⟨⟨⟨hj1a, hj1L⟩, hdan⟩, hpB⟩, hRB⟩, heB⟩, hlr⟩⟩ := hok
  have reach (k : ℕ) (hk : k < Aster71.Swell.many (j - i) 2 rem) : i + rem + 2 * k < j := by
    have := (Aster71.Swell.within (by decide : 0 < 2) hrem).mp hk; omega
  let fg (k : ℕ) := i + rem + 2 * k
  let fh (k : ℕ) := min (fg k) p
  let fs (k : ℕ) := min R (w - fg k)
  let fe (k : ℕ) := min (a - fg k) (L - 2 * fg k)
  let fl (k : ℕ) := min z (min (fh k) (fs k / 2))
  let fr (k : ℕ) := min (fl k + 1) (fs k + 1 - fh k)
  have hfg : Aster71.Swell.LinearOn (Aster71.Swell.many (j - i) 2 rem) fg :=
    ⟨↑(i + rem), 2, fun k _ => by dsimp only [fg]; omega⟩
  have hfh : Aster71.Swell.LinearOn (Aster71.Swell.many (j - i) 2 rem) fh := by
    rcases hpB with hp1 | hp2
    · exact ⟨↑(i + rem), 2, fun k hk => by have := reach k hk; dsimp only [fh, fg]; omega⟩
    · exact ⟨↑p, 0, fun k hk => by have := reach k hk; dsimp only [fh, fg]; omega⟩
  have hfs : Aster71.Swell.LinearOn (Aster71.Swell.many (j - i) 2 rem) fs := by
    rcases hRB with hR1 | hR2
    · exact ⟨↑(w - (i + rem)), -2, fun k hk => by have := reach k hk; dsimp only [fs, fg]; omega⟩
    · exact ⟨↑R, 0, fun k hk => by have := reach k hk; dsimp only [fs, fg]; omega⟩
  have hfs2 : Aster71.Swell.LinearOn (Aster71.Swell.many (j - i) 2 rem) (fun k => fs k / 2) := by
    rcases hRB with hR1 | hR2
    · exact ⟨↑((w - (i + rem)) / 2), -1, fun k hk => by have := reach k hk; dsimp only [fs, fg]; omega⟩
    · exact ⟨↑(R / 2), 0, fun k hk => by have := reach k hk; dsimp only [fs, fg]; omega⟩
  have hfe : Aster71.Swell.LinearOn (Aster71.Swell.many (j - i) 2 rem) fe := by
    rcases heB with he1 | he2
    · exact ⟨↑(a - (i + rem)), -2, fun k hk => by have := reach k hk; dsimp only [fe, fg]; omega⟩
    · exact ⟨↑(L - 2 * (i + rem)), -4, fun k hk => by have := reach k hk; dsimp only [fe, fg]; omega⟩
  have hmono_h (k : ℕ) (hk : k < Aster71.Swell.many (j - i) 2 rem) :
      min i p ≤ fh k ∧ fh k ≤ min (j - 1) p := by
    have := reach k hk; dsimp only [fh, fg]; omega
  have hmono_s (k : ℕ) (hk : k < Aster71.Swell.many (j - i) 2 rem) :
      min R (w - (j - 1)) ≤ fs k ∧ fs k ≤ min R (w - i) := by
    have := reach k hk; dsimp only [fs, fg]; omega
  have hflr : Aster71.Swell.LinearOn (Aster71.Swell.many (j - i) 2 rem) fl ∧
      Aster71.Swell.LinearOn (Aster71.Swell.many (j - i) 2 rem) fr := by
    split at hlr
    next h1 =>
      split at hlr
      next h2 =>
        simp only [show (0 : ℕ) = 1 ↔ False by decide, ite_false,
          Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, nat_div_eq] at hlr
        have hfl_h (k : ℕ) (hk : k < Aster71.Swell.many (j - i) 2 rem) : fl k = fh k := by
          have := hmono_h k hk; have := hmono_s k hk; dsimp only [fl]; omega
        obtain ⟨a0, b0, hfh'⟩ := hfh
        refine ⟨⟨a0, b0, fun k hk => by rw [hfl_h k hk]; exact hfh' k hk⟩, ?_⟩
        rcases hlr with hzero | ⟨hhs, hrc⟩
        · exact ⟨0, 0, fun k hk => by have := hmono_h k hk; have := hmono_s k hk; dsimp only [fr]; omega⟩
        · rcases hrc with hle1 | hge1
          · exact ⟨a0 + 1, b0, fun k hk => by
              have := hmono_h k hk; have := hmono_s k hk; have := hfl_h k hk; have := hfh' k hk
              dsimp only [fr]; omega⟩
          · obtain ⟨sa, sb, hfs'⟩ := hfs
            exact ⟨sa + 1 - a0, sb - b0, fun k hk => by
              have := hmono_h k hk; have := hmono_s k hk; have := hfl_h k hk; have h1 := hfh' k hk; have h2 := hfs' k hk
              have h3 : (fr k : ℤ) = (fs k : ℤ) + 1 - fh k := by dsimp only [fr]; omega
              linarith⟩
      next h2 =>
        split at hlr
        next h3 =>
          simp only [show (2 : ℕ) = 1 ↔ False by decide, ite_false,
            Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, nat_div_eq] at hlr
          have hfl_z (k : ℕ) (hk : k < Aster71.Swell.many (j - i) 2 rem) : fl k = z := by
            have := hmono_h k hk; have := hmono_s k hk; dsimp only [fl]; omega
          refine ⟨⟨↑z, 0, fun k hk => by rw [hfl_z k hk]; omega⟩, ?_⟩
          rcases hlr with hzero | ⟨hhs, hrc⟩
          · exact ⟨0, 0, fun k hk => by have := hmono_h k hk; have := hmono_s k hk; dsimp only [fr]; omega⟩
          · rcases hrc with hle1 | hge1
            · exact ⟨↑(z + 1), 0, fun k hk => by
                have := hmono_h k hk; have := hmono_s k hk; have := hfl_z k hk
                dsimp only [fr]; omega⟩
            · obtain ⟨a0, b0, hfh'⟩ := hfh; obtain ⟨sa, sb, hfs'⟩ := hfs
              exact ⟨sa + 1 - a0, sb - b0, fun k hk => by
                have := hmono_h k hk; have := hmono_s k hk; have := hfl_z k hk; have h1 := hfh' k hk; have h2 := hfs' k hk
                have h3 : (fr k : ℤ) = (fs k : ℤ) + 1 - fh k := by dsimp only [fr]; omega
                linarith⟩
        next => cases hlr
    next h1 =>
      split at hlr
      next h2 =>
        split at hlr
        next h3 =>
          simp only [show (1 : ℕ) = 1 ↔ True by decide, ite_true,
            Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, nat_div_eq] at hlr
          have hfl_s (k : ℕ) (hk : k < Aster71.Swell.many (j - i) 2 rem) : fl k = fs k / 2 := by
            have := hmono_h k hk; have := hmono_s k hk; dsimp only [fl]; omega
          obtain ⟨a0, b0, hfs2'⟩ := hfs2
          refine ⟨⟨a0, b0, fun k hk => by rw [hfl_s k hk]; exact hfs2' k hk⟩, ?_⟩
          rcases hlr with hzero | ⟨hhs, hrc⟩
          · exact ⟨0, 0, fun k hk => by have := hmono_h k hk; have := hmono_s k hk; dsimp only [fr]; omega⟩
          · rcases hrc with hle1 | hge1
            · exact ⟨a0 + 1, b0, fun k hk => by
                have hle : fl k + 1 ≤ fs k + 1 - fh k := by
                  have := hmono_h k hk; have := hmono_s k hk; have := hfl_s k hk; omega
                have hfr : fr k = fl k + 1 := Nat.min_eq_left hle
                rw [hfr, hfl_s k hk, Nat.cast_add, Nat.cast_one, hfs2' k hk]; ring⟩
            · obtain ⟨ha, hb, hfh'⟩ := hfh; obtain ⟨sa, sb, hfs'⟩ := hfs
              exact ⟨sa + 1 - ha, sb - hb, fun k hk => by
                have := hmono_h k hk; have := hmono_s k hk; have := hfl_s k hk; have h1 := hfh' k hk; have h2 := hfs' k hk
                have h3 : (fr k : ℤ) = (fs k : ℤ) + 1 - fh k := by dsimp only [fr]; omega
                linarith⟩
        next h3 =>
          split at hlr
          next h4 =>
            simp only [show (2 : ℕ) = 1 ↔ False by decide, ite_false,
              Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, nat_div_eq] at hlr
            have hfl_z (k : ℕ) (hk : k < Aster71.Swell.many (j - i) 2 rem) : fl k = z := by
              have := hmono_h k hk; have := hmono_s k hk; dsimp only [fl]; omega
            refine ⟨⟨↑z, 0, fun k hk => by rw [hfl_z k hk]; omega⟩, ?_⟩
            rcases hlr with hzero | ⟨hhs, hrc⟩
            · exact ⟨0, 0, fun k hk => by have := hmono_h k hk; have := hmono_s k hk; dsimp only [fr]; omega⟩
            · rcases hrc with hle1 | hge1
              · exact ⟨↑(z + 1), 0, fun k hk => by
                  have := hmono_h k hk; have := hmono_s k hk; have := hfl_z k hk
                  dsimp only [fr]; omega⟩
              · obtain ⟨ha, hb, hfh'⟩ := hfh; obtain ⟨sa, sb, hfs'⟩ := hfs
                exact ⟨sa + 1 - ha, sb - hb, fun k hk => by
                  have := hmono_h k hk; have := hmono_s k hk; have := hfl_z k hk; have h1 := hfh' k hk; have h2 := hfs' k hk
                  have h3 : (fr k : ℤ) = (fs k : ℤ) + 1 - fh k := by dsimp only [fr]; omega
                  linarith⟩
          next => cases hlr
      next => cases hlr
  exact (massFits hfg hfh hfs hfe hflr.1 hflr.2).congr fun k hk =>
    four_massAt_eq (by have := reach k hk; omega) hdan

private def fastSeg (a w z p R L d n i j : ℕ) : ℕ :=
  if Nat.blt 6 (Nat.sub j i) && segOk a w z p R L d n i j then
    (Aster71.Swell.fifthPanel (fun g => Int.ofNat (Nat.mul 4 (mass115 a w z p R L d n g))) i j / 2880).toNat
  else
    tally115 (mass115 a w z p R L d n) i (Nat.sub j i)

private theorem fastSeg_eq {a w z p R L d n i j : ℕ} (hij : i ≤ j) :
    fastSeg a w z p R L d n i j = ∑ g ∈ Finset.Ico i j, massAt a w z p R L d n g := by
  unfold fastSeg
  cases h : Nat.blt 6 (Nat.sub j i) && segOk a w z p R L d n i j
  · simp only [Bool.false_eq_true, ite_false, tally115_eq, Nat.sub_eq,
      show i + (j - i) = j by omega, show mass115 a w z p R L d n = massAt a w z p R L d n
        from funext (mass115_eq a w z p R L d n)]
  · simp only [Bool.and_eq_true] at h
    simp only [ite_true]
    rw [mass_panel h.2, Int.mul_ediv_cancel_left _ (by decide)]
    rw [← Nat.cast_sum, Int.toNat_natCast]

private def insCut (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if Nat.blt x y then x :: y :: ys
    else if Nat.beq x y then y :: ys
    else y :: insCut x ys

private def sortCuts : List ℕ → List ℕ
  | [] => []
  | x :: xs => insCut x (sortCuts xs)

private def sumCuts (a w z p R L d n : ℕ) : ℕ → List ℕ → ℕ
  | cur, [] => fastSeg a w z p R L d n cur (Nat.add w 1)
  | cur, b :: bs =>
    ln115 (mt115 (if Nat.ble cur b then b else cur) (Nat.add w 1)) fun nxt =>
    Nat.add (fastSeg a w z p R L d n cur nxt) (sumCuts a w z p R L d n nxt bs)

private theorem sumCuts_eq {a w z p R L d n cur : ℕ} (hc : cur ≤ w + 1) (bs : List ℕ) :
    sumCuts a w z p R L d n cur bs = ∑ g ∈ Finset.Ico cur (w + 1), massAt a w z p R L d n g := by
  induction bs generalizing cur with
  | nil => exact fastSeg_eq hc
  | cons b bs ih =>
    unfold sumCuts
    rw [ln115_eq, mt115_eq]
    simp only [Nat.add_eq]
    let nxt := min (if Nat.ble cur b then b else cur) (w + 1)
    have h1 : cur ≤ nxt := by
      unfold nxt; simp only [Nat.ble_eq]; split <;> omega
    have h2 : nxt ≤ w + 1 := min_le_right ..
    rw [fastSeg_eq h1, ih h2, Finset.sum_Ico_consecutive _ h1 h2]

def area115 (a w z p R L d n : ℕ) :=
  let cuts := sortCuts [
    p, z, Nat.sub w R, Nat.add (Nat.sub w R) 1,
    Nat.sub L a, Nat.add (Nat.sub L a) 1, a, Nat.div L 2,
    Nat.sub w (Nat.mul 2 z), Nat.add (Nat.sub w (Nat.mul 2 z)) 1,
    Nat.div R 2, Nat.add (Nat.div R 2) 1,
    Nat.div w 3, Nat.add (Nat.div w 3) 1,
    Nat.sub w (Nat.mul 2 p), Nat.add (Nat.sub w (Nat.mul 2 p)) 1,
    Nat.sub (Nat.sub w p) z, Nat.add (Nat.sub (Nat.sub w p) z) 1,
    Nat.sub (Nat.add w 1) p, Nat.sub R z, Nat.add (Nat.sub R z) 1, Nat.add R 1,
    Nat.div (Nat.sub w z) 2, Nat.add (Nat.div (Nat.sub w z) 2) 1,
    Nat.div (Nat.add w 1) 2, Nat.add (Nat.div (Nat.add w 1) 2) 1,
    Nat.sub (Nat.add w 2) (Nat.mul 2 p), Nat.add (Nat.sub R (Nat.div R 2)) 1,
    Nat.add (Nat.div (Nat.add w 1) 3) 1]
  sumCuts a w z p R L d n 0 cuts

theorem area115_eq (a w z p R L d n : ℕ) :
    rectangle (massAt a w z p R L d n) (w+1) 256 = area115 a w z p R L d n := by
  rw [rectangle_eq, area115, sumCuts_eq (Nat.zero_le _), ← Finset.range_eq_Ico]
end Aster71.Bevel.Tilt

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem longFee6 : Tilt.bill 144500 63000 16141 26228 32283 182703 107381 = 22080843619097167108984 + Hinge.correction 144500 63000 26228 107381 := by
  have hg : Guards 144500 63000 16141 26228 32283 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16141 26228 32283 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22080843619097167108984) (C:=874027800239912378486) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume6 : Tilt.volume 144500 63000 16141 26228 32283 182703 132078 (107381*178315) = 5824513708895994781128364101 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee7 : Tilt.bill 144500 63000 16937 25525 33875 182703 107381 = 22417987286513289591285 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16937 25525 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25525 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22417987286513289591285) (C:=522322230115101929790) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume7 : Tilt.volume 144500 63000 16937 25525 33875 182703 132078 (107381*178315) = 5913816246054494201815336163 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee8 : Tilt.bill 144500 63000 16737 25525 33474 182703 107381 = 22315970054884811903419 + Hinge.correction 144500 63000 25525 107381 := by
  have hg : Guards 144500 63000 16737 25525 33474 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16737 25525 33474 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22315970054884811903419) (C:=595363481055235749576) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume8 : Tilt.volume 144500 63000 16737 25525 33474 182703 132078 (107381*178315) = 5886766105027989313049026323 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem longFee3 : Tilt.bill 144500 63000 16141 27174 32283 182703 107381 = 22198422499653953230303 + Hinge.correction 144500 63000 27174 107381 := by
  have hg : Guards 144500 63000 16141 27174 32283 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16141 27174 32283 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22198422499653953230303) (C:=900649876323945201286) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume3 : Tilt.volume 144500 63000 16141 27174 32283 182703 132078 (107381*178315) = 5855842144254339221659421636 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee4 : Tilt.bill 144500 63000 15561 27174 31122 182703 107381 = 21745722320836062005904 + Hinge.correction 144500 63000 27174 107381 := by
  have hg : Guards 144500 63000 15561 27174 31122 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15561 27174 31122 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21745722320836062005904) (C:=1226340624151460480178) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume4 : Tilt.volume 144500 63000 15561 27174 31122 182703 132078 (107381*178315) = 5735141197923053075218176734 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee5 : Tilt.bill 144500 63000 16737 26228 33474 182703 107381 = 22446144451442581317754 + Hinge.correction 144500 63000 26228 107381 := by
  have hg : Guards 144500 63000 16737 26228 33474 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16737 26228 33474 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22446144451442581317754) (C:=611943982788203550161) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume5 : Tilt.volume 144500 63000 16737 26228 33474 182703 132078 (107381*178315) = 5921600511726829078858585115 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem longFee0 : Tilt.bill 144500 63000 14994 28867 29988 182703 107381 = 21285270815761997620369 + Hinge.correction 144500 63000 28867 107381 := by
  have hg : Guards 144500 63000 14994 28867 29988 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14994 28867 29988 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21285270815761997620369) (C:=1672843308629971197909) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume0 : Tilt.volume 144500 63000 14994 28867 29988 182703 132078 (107381*178315) = 5611778016823952654875980052 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee1 : Tilt.bill 144500 63000 15561 28048 31122 182703 107381 = 21806181245951054580633 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 15561 28048 31122 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 15561 28048 31122 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21806181245951054580633) (C:=1253622389426267292318) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume1 : Tilt.volume 144500 63000 15561 28048 31122 182703 132078 (107381*178315) = 5751157138131569641772223895 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee2 : Tilt.bill 144500 63000 14994 28048 29988 182703 107381 = 21263366843679431427295 + Hinge.correction 144500 63000 28048 107381 := by
  have hg : Guards 144500 63000 14994 28048 29988 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 14994 28048 29988 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=21263366843679431427295) (C:=1644192221807343787950) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume2 : Tilt.volume 144500 63000 14994 28048 29988 182703 132078 (107381*178315) = 5606008318898290072480028767 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem longFee9 : Tilt.bill 144500 63000 18401 25200 36802 182703 107381 = 22851370389897568693879 + Hinge.correction 144500 63000 25200 107381 := by
  have hg : Guards 144500 63000 18401 25200 36802 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 18401 25200 36802 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22851370389897568693879) (C:=147554194686580256320) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume9 : Tilt.volume 144500 63000 18401 25200 36802 182703 132078 (107381*178315) = 6027797529169738762451299515 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem longFee10 : Tilt.bill 144500 63000 16937 25200 33875 182703 107381 = 22345441863839620581870 + Hinge.correction 144500 63000 25200 107381 := by
  have hg : Guards 144500 63000 16937 25200 33875 24797 107381 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 144500 63000 16937 25200 33875 107381 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=22345441863839620581870) (C:=514138273255997559225) hg hr (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 144500+63000-24797 = 182703 from rfl] at hbill
  exact hbill

theorem longVolume10 : Tilt.volume 144500 63000 16937 25200 33875 182703 132078 (107381*178315) = 5894348088240387641096712413 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

def run0 : Cuts := base 14994 28867 29988 (by decide)
theorem fee0 : bill 144500 63000 run0 182703 107381 = 21285270815761997620369 := by
  have hc : 107381+63000 ≤ 144500+28867+1 := by decide
  rw [run0,billBase,longFee0,no_tail hc,Nat.add_zero]
theorem vol0 : volume 144500 63000 run0 182703 132078 (107381*178315) = 5611778016823952654875980052 := by
  rw [run0,volumeBase,longVolume0]

def run1 : Cuts := plus run0 15561 28048 31122 (by decide) (by decide) (by decide) (by decide)
theorem fee1 : bill 144500 63000 run1 182703 107381 = 21828085218033620773707 := by
  exact longSolve run0 run1 15561 28048 31122 14994 29988
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee0 longFee1 longFee2 (by decide +kernel)
theorem vol1 : volume 144500 63000 run1 182703 132078 (107381*178315) = 5756926836057232224168175180 := by
  exact volumeSolve run0 run1 15561 28048 31122 14994 29988
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol0 longVolume1 longVolume2 (by decide +kernel)

def run2 : Cuts := plus run1 16141 27174 32283 (by decide) (by decide) (by decide) (by decide)
theorem fee2 : bill 144500 63000 run2 182703 107381 = 22280785396851511998106 := by
  exact longSolve run1 run2 16141 27174 32283 15561 31122
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee1 longFee3 longFee4 (by decide +kernel)
theorem vol2 : volume 144500 63000 run2 182703 132078 (107381*178315) = 5877627782388518370609420082 := by
  exact volumeSolve run1 run2 16141 27174 32283 15561 31122
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol1 longVolume3 longVolume4 (by decide +kernel)

def run3 : Cuts := plus run2 16737 26228 33474 (by decide) (by decide) (by decide) (by decide)
theorem fee3 : bill 144500 63000 run3 182703 107381 = 22646086229196926206876 := by
  exact longSolve run2 run3 16737 26228 33474 16141 32283
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee2 longFee5 longFee6 (by decide +kernel)
theorem vol3 : volume 144500 63000 run3 182703 132078 (107381*178315) = 5974714585219352668339641096 := by
  exact volumeSolve run2 run3 16737 26228 33474 16141 32283
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol2 longVolume5 longVolume6 (by decide +kernel)

def run4 : Cuts := plus run3 16937 25525 33875 (by decide) (by decide) (by decide) (by decide)
theorem fee4 : bill 144500 63000 run4 182703 107381 = 22748103460825403894742 := by
  exact longSolve run3 run4 16937 25525 33875 16737 33474
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee3 longFee7 longFee8 (by decide +kernel)
theorem vol4 : volume 144500 63000 run4 182703 132078 (107381*178315) = 6001764726245857557105950936 := by
  exact volumeSolve run3 run4 16937 25525 33875 16737 33474
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol3 longVolume7 longVolume8 (by decide +kernel)

def run5 : Cuts := plus run4 18401 25200 36802 (by decide) (by decide) (by decide) (by decide)
theorem fee5 : bill 144500 63000 run5 182703 107381 = 23254031986883352006751 := by
  exact longSolve run4 run5 18401 25200 36802 16937 33875
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    fee4 longFee9 longFee10 (by decide +kernel)
theorem vol5 : volume 144500 63000 run5 182703 132078 (107381*178315) = 6135214167175208678460538038 := by
  exact volumeSolve run4 run5 18401 25200 36802 16937 33875
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    vol4 longVolume9 longVolume10 (by decide +kernel)

theorem towerLarge [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144) :
    39309206005659250002803894 ≤ finrank k (vault pin msg 107381 144500 63000 63000 132078 (107381*178315)) :=
  facetBound (cutFrame:=run5) pin msg hi (by decide) fee5 vol5 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

def cuttowerSmall : Cuts := ⟨840,955,1320,1481,1680,1910,by decide,by decide,by decide,by decide⟩

theorem towerSmallVolumeA : Tilt.volume 7619 3284 840 1481 1680 9622 132078 (5656*178315-0) = 2328160071274238908742 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem towerSmallVolumeB : Tilt.volume 7619 3284 955 1320 1910 9622 132078 (5656*178315-0) = 2389666679893404363226 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem towerSmallVolumeI : Tilt.volume 7619 3284 840 1320 1680 9622 132078 (5656*178315-0) = 2289344802511568539682 :=
  facetVolume (by decide) (by decide) (by decide) (by rw [Aster71.Bevel.Tilt.area115_eq]; decide +kernel)

theorem towerSmallVolume : volume 7619 3284 cuttowerSmall 9622 132078 (5656*178315-0) = 2428481948656074732286 := by
  have h := volumeSplit 7619 3284 cuttowerSmall 9622 132078 (5656*178315-0)
  rw [show cuttowerSmall.z = 840 from rfl,show cuttowerSmall.zBound = 955 from rfl,
    show cuttowerSmall.p = 1320 from rfl,show cuttowerSmall.P = 1481 from rfl,
    show cuttowerSmall.r = 1680 from rfl,show cuttowerSmall.R = 1910 from rfl,
    towerSmallVolumeA,towerSmallVolumeB,towerSmallVolumeI] at h
  exact splitSolve h (by decide +kernel)

theorem towerSmallFee5656A : Tilt.bill 7619 3284 840 1481 1680 9622 5656 = 8828102351078527 := by
  have hg : Guards 7619 3284 840 1481 1680 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 840 1481 1680 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=8828102351078527) (C:=369548323360783) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656B : Tilt.bill 7619 3284 955 1320 1910 9622 5656 = 9061630766044181 := by
  have hg : Guards 7619 3284 955 1320 1910 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 955 1320 1910 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=9061630766044181) (C:=63934959467082) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656I : Tilt.bill 7619 3284 840 1320 1680 9622 5656 = 8682458343698355 := by
  have hg : Guards 7619 3284 840 1320 1680 1281 5656 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 7619 3284 840 1320 1680 5656 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=8682458343698355) (C:=335543245732737) hg hr (by decide) (by decide) (by decide) (by decide)
    (by rw [← Aster71.Bevel.Tilt.quick36_eq]; decide +kernel) (by decide +kernel)
  rw [show 7619+3284-1281 = 9622 from rfl] at hbill
  exact hbill

theorem towerSmallFee5656 : bill 7619 3284 cuttowerSmall 9622 5656 = 9207274773424353 := by
  have h := billSplit 7619 3284 cuttowerSmall 9622 5656
  rw [show cuttowerSmall.z = 840 from rfl,show cuttowerSmall.zBound = 955 from rfl,
    show cuttowerSmall.p = 1320 from rfl,show cuttowerSmall.P = 1481 from rfl,
    show cuttowerSmall.r = 1680 from rfl,show cuttowerSmall.R = 1910 from rfl,
    towerSmallFee5656A,towerSmallFee5656B,towerSmallFee5656I] at h
  exact splitSolve h (by decide +kernel)

theorem towerSmall [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144) :
    14850110451521139454 ≤ finrank k (vault pin msg 5656 7619 3284 3284 132078 (5656*178315)) :=
  facetBound (cutFrame:=cuttowerSmall) pin msg hi (by decide) towerSmallFee5656 towerSmallVolume (by decide +kernel)

end Aster71.Bevel.Tilt.Mix
end
end
