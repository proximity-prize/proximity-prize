import ProximityPrize.SubmissionLower.FundCodec103
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace Aster71.Swell.Bill
open Biv

def p0 (n : ℕ) : ℕ → ℕ
  | 0 => (6+n*(33+n*(63+n*36)))/6
  | 1 => (12+n*(57+n*(81+n*36)))/6
  | 2 => (24+n*(87+n*(99+n*36)))/6
  | 3 => (42+n*(123+n*(117+n*36)))/6
  | 4 => (66+n*(165+n*(135+n*36)))/6
  | _ => (96+n*(213+n*(153+n*36)))/6

theorem p0_eq (w : ℕ) : p0 (w/6) (w%6) = momentN 0 w := by
  unfold momentN
  generalize he : w%6=r
  have hr : r<6 := he ▸ Nat.mod_lt w (by decide)
  generalize w/6=n
  by_cases hn : n<3
  · clear he
    interval_cases n <;> interval_cases r <;> decide +kernel
  obtain ⟨q,rfl⟩ : ∃ q, n=q+3 := ⟨n-3,by omega⟩
  have h0 : (q+4)*(q+5)*(q+6) = 6*((q+4)*(q+5)*(q+6)/6) := by
    have h := Nat.factorial_dvd_ascFactorial (q+4) 3
    have hs : (q+4)*(q+5)*(q+6)=(q+4).ascFactorial 3 := by
      simp only [Nat.ascFactorial]; ring
    rw [hs]
    exact (Nat.mul_div_cancel' h).symm
  have h1 : (q+3)*(q+4)*(q+5) = 6*((q+3)*(q+4)*(q+5)/6) := by
    have h := Nat.factorial_dvd_ascFactorial (q+3) 3
    have hs : (q+3)*(q+4)*(q+5)=(q+3).ascFactorial 3 := by
      simp only [Nat.ascFactorial]; ring
    rw [hs]
    exact (Nat.mul_div_cancel' h).symm
  have h2 : (q+2)*(q+3)*(q+4) = 6*((q+2)*(q+3)*(q+4)/6) := by
    have h := Nat.factorial_dvd_ascFactorial (q+2) 3
    have hs : (q+2)*(q+3)*(q+4)=(q+2).ascFactorial 3 := by
      simp only [Nat.ascFactorial]; ring
    rw [hs]
    exact (Nat.mul_div_cancel' h).symm
  interval_cases r
  · change (6+(q+3)*(33+(q+3)*(63+(q+3)*36)))/6 = (((q+4)*(q+5)*(q+6)/6)*1+(((q+3)*(q+4)*(q+5)/6)*19+(((q+2)*(q+3)*(q+4)/6)*16+0)))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 1*h0.symm + 19*h1.symm + 16*h2.symm
  · change (12+(q+3)*(57+(q+3)*(81+(q+3)*36)))/6 = (((q+4)*(q+5)*(q+6)/6)*2+(((q+3)*(q+4)*(q+5)/6)*23+(((q+2)*(q+3)*(q+4)/6)*11+0)))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 2*h0.symm + 23*h1.symm + 11*h2.symm
  · change (24+(q+3)*(87+(q+3)*(99+(q+3)*36)))/6 = (((q+4)*(q+5)*(q+6)/6)*4+(((q+3)*(q+4)*(q+5)/6)*25+(((q+2)*(q+3)*(q+4)/6)*7+0)))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 4*h0.symm + 25*h1.symm + 7*h2.symm
  · change (42+(q+3)*(123+(q+3)*(117+(q+3)*36)))/6 = (((q+4)*(q+5)*(q+6)/6)*7+(((q+3)*(q+4)*(q+5)/6)*25+(((q+2)*(q+3)*(q+4)/6)*4+0)))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 7*h0.symm + 25*h1.symm + 4*h2.symm
  · change (66+(q+3)*(165+(q+3)*(135+(q+3)*36)))/6 = (((q+4)*(q+5)*(q+6)/6)*11+(((q+3)*(q+4)*(q+5)/6)*23+(((q+2)*(q+3)*(q+4)/6)*2+0)))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 11*h0.symm + 23*h1.symm + 2*h2.symm
  · change (96+(q+3)*(213+(q+3)*(153+(q+3)*36)))/6 = (((q+4)*(q+5)*(q+6)/6)*16+(((q+3)*(q+4)*(q+5)/6)*19+(((q+2)*(q+3)*(q+4)/6)*1+0)))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 16*h0.symm + 19*h1.symm + 1*h2.symm

def p1 (n : ℕ) : ℕ → ℕ
  | 0 => (0+n*(72+n*(384+n*(708+n*396))))/24
  | 1 => (24+n*(252+n*(804+n*(972+n*396))))/24
  | 2 => (96+n*(612+n*(1356+n*(1236+n*396))))/24
  | 3 => (240+n*(1176+n*(2040+n*(1500+n*396))))/24
  | 4 => (504+n*(1992+n*(2856+n*(1764+n*396))))/24
  | _ => (912+n*(3084+n*(3804+n*(2028+n*396))))/24

theorem p1_eq (w : ℕ) : p1 (w/6) (w%6) = momentN 1 w := by
  unfold momentN
  generalize he : w%6=r
  have hr : r<6 := he ▸ Nat.mod_lt w (by decide)
  generalize w/6=n
  by_cases hn : n<4
  · clear he
    interval_cases n <;> interval_cases r <;> decide +kernel
  obtain ⟨q,rfl⟩ : ∃ q, n=q+4 := ⟨n-4,by omega⟩
  have h0 : (q+5)*(q+6)*(q+7)*(q+8) = 24*((q+5)*(q+6)*(q+7)*(q+8)/24) := by
    have h := Nat.factorial_dvd_ascFactorial (q+5) 4
    have hs : (q+5)*(q+6)*(q+7)*(q+8)=(q+5).ascFactorial 4 := by
      simp only [Nat.ascFactorial]; ring
    rw [hs]
    exact (Nat.mul_div_cancel' h).symm
  have h1 : (q+4)*(q+5)*(q+6)*(q+7) = 24*((q+4)*(q+5)*(q+6)*(q+7)/24) := by
    have h := Nat.factorial_dvd_ascFactorial (q+4) 4
    have hs : (q+4)*(q+5)*(q+6)*(q+7)=(q+4).ascFactorial 4 := by
      simp only [Nat.ascFactorial]; ring
    rw [hs]
    exact (Nat.mul_div_cancel' h).symm
  have h2 : (q+3)*(q+4)*(q+5)*(q+6) = 24*((q+3)*(q+4)*(q+5)*(q+6)/24) := by
    have h := Nat.factorial_dvd_ascFactorial (q+3) 4
    have hs : (q+3)*(q+4)*(q+5)*(q+6)=(q+3).ascFactorial 4 := by
      simp only [Nat.ascFactorial]; ring
    rw [hs]
    exact (Nat.mul_div_cancel' h).symm
  have h3 : (q+2)*(q+3)*(q+4)*(q+5) = 24*((q+2)*(q+3)*(q+4)*(q+5)/24) := by
    have h := Nat.factorial_dvd_ascFactorial (q+2) 4
    have hs : (q+2)*(q+3)*(q+4)*(q+5)=(q+2).ascFactorial 4 := by
      simp only [Nat.ascFactorial]; ring
    rw [hs]
    exact (Nat.mul_div_cancel' h).symm
  interval_cases r
  · change (0+(q+4)*(72+(q+4)*(384+(q+4)*(708+(q+4)*396))))/24 = (((q+5)*(q+6)*(q+7)*(q+8)/24)*0+(((q+4)*(q+5)*(q+6)*(q+7)/24)*65+(((q+3)*(q+4)*(q+5)*(q+6)/24)*245+(((q+2)*(q+3)*(q+4)*(q+5)/24)*86+0))))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 0*h0.symm + 65*h1.symm + 245*h2.symm + 86*h3.symm
  · change (24+(q+4)*(252+(q+4)*(804+(q+4)*(972+(q+4)*396))))/24 = (((q+5)*(q+6)*(q+7)*(q+8)/24)*1+(((q+4)*(q+5)*(q+6)*(q+7)/24)*97+(((q+3)*(q+4)*(q+5)*(q+6)/24)*244+(((q+2)*(q+3)*(q+4)*(q+5)/24)*54+0))))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 1*h0.symm + 97*h1.symm + 244*h2.symm + 54*h3.symm
  · change (96+(q+4)*(612+(q+4)*(1356+(q+4)*(1236+(q+4)*396))))/24 = (((q+5)*(q+6)*(q+7)*(q+8)/24)*4+(((q+4)*(q+5)*(q+6)*(q+7)/24)*134+(((q+3)*(q+4)*(q+5)*(q+6)/24)*227+(((q+2)*(q+3)*(q+4)*(q+5)/24)*31+0))))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 4*h0.symm + 134*h1.symm + 227*h2.symm + 31*h3.symm
  · change (240+(q+4)*(1176+(q+4)*(2040+(q+4)*(1500+(q+4)*396))))/24 = (((q+5)*(q+6)*(q+7)*(q+8)/24)*10+(((q+4)*(q+5)*(q+6)*(q+7)/24)*173+(((q+3)*(q+4)*(q+5)*(q+6)/24)*197+(((q+2)*(q+3)*(q+4)*(q+5)/24)*16+0))))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 10*h0.symm + 173*h1.symm + 197*h2.symm + 16*h3.symm
  · change (504+(q+4)*(1992+(q+4)*(2856+(q+4)*(1764+(q+4)*396))))/24 = (((q+5)*(q+6)*(q+7)*(q+8)/24)*21+(((q+4)*(q+5)*(q+6)*(q+7)/24)*208+(((q+3)*(q+4)*(q+5)*(q+6)/24)*160+(((q+2)*(q+3)*(q+4)*(q+5)/24)*7+0))))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 21*h0.symm + 208*h1.symm + 160*h2.symm + 7*h3.symm
  · change (912+(q+4)*(3084+(q+4)*(3804+(q+4)*(2028+(q+4)*396))))/24 = (((q+5)*(q+6)*(q+7)*(q+8)/24)*38+(((q+4)*(q+5)*(q+6)*(q+7)/24)*236+(((q+3)*(q+4)*(q+5)*(q+6)/24)*119+(((q+2)*(q+3)*(q+4)*(q+5)/24)*3+0))))
    symm
    apply Nat.eq_div_of_mul_eq_right (by decide)
    linear_combination (norm := ring) 38*h0.symm + 236*h1.symm + 119*h2.symm + 3*h3.symm


open Tests Contact Banner Census
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def mass (a w : ℕ) := (a+1)*p0 (w/6) (w%6)-p1 (w/6) (w%6)

theorem mass_eq (a w : ℕ) : mass a w = massFast a w := by
  rw [mass,p0_eq,p1_eq,massFast]

def part (a w j : ℕ) :=
  let d := w-j
  (2*mass (a-d) j + d*(mass a j + mass (a-d+1) j)
    -d*(mass (a-1) (j-1) + mass (a-d) (j-1)))/2

theorem part_eq (a w j : ℕ) : part a w j = prefixMass a w j := by
  simp only [part,prefixMass,mass_eq]

def discount (a w b u z q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps =>
    let s := Tiers.stop w u q p.1
    (if q<s then (part a w s - part (a-b) (w-u) (s-q))*(Tiers.first z ps-p.2)
      else 0) + discount a w b u z q ps

theorem discount_eq (a w b u z q : ℕ) (ps : List (ℕ × ℕ)) :
    discount a w b u z q ps = Tiers.rebate a w b u z q ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [discount,Tiers.rebate,part_eq,ih]

def test (h : Tiers) (b u a w l e p i j : ℕ) :=
  decide (admitted b u ∧ 0<e ∧ 4≤ i ∧ i≤ j ∧ j+u≤w ∧ w≤a ∧ w-u≤a-b ∧
    b*a<2130706433 ∧ l<4000000 ∧ Tiers.valid h.z h.levels=true ∧
    Tests.check (fun q => decide ((mass a w-mass (a-b) (w-u))*h.z ≤
      h.cap+discount a w b u h.z (q+3) h.levels)) (u-2)=true) &&
  plainNodeTest b u a w l e p (u*w/6) h.z &&
  h.levels.all (fun t => plainNodeTest b u a w l e p t.1 t.2)



theorem test_eq (h : Tiers) (b u a w l e p i j : ℕ) :
    test h b u a w l e p i j = h.test b u a w l e p i j := by
  simp only [test,Tiers.test,mass_eq,discount_eq]

def fits (b u c v x y : ℕ) (z : Coupon) :=
  let i := z.w/3
  let j := 2*z.w/3
  test z.fst b u z.a z.w z.l z.block.scale x i j &&
    test z.snd c v z.a z.w z.l z.block.scale y i j &&
    decide (z.fst.cost z.a z.w b u i j + z.snd.cost z.a z.w c v i j ≤ z.c)



theorem fits_eq : fits b u c v x y = fitsOne b u c v x y := by
  funext a
  simp only [fits,fitsOne,test_eq]

theorem plan {zs : List Coupon} (hr : ready (b+c) (u+v) (131071*(b+c)) zs=true)
    (hf : zs.all (fits b u c v x y)=true)
    (hc : Allows b u c v n x ∧ Allows c v b u p y ∧
      Below b u (256+b) (111+u) n ∧ Below c v (256+c) (111+v) p) :
    JointPlan b u n c v p := by
  rw [fits_eq] at hf
  exact planned hr hf hc

end Aster71.Swell.Bill

-- FUND_PACK_CODEC_V3
namespace Aster71.Tests
def r1s (xs : List Nat) : List (List Window) := xs.map (r103 1)

def rw103 (n p : Nat) : List (List Window) :=
  let rec rep (w : List Window) : Nat → List (List Window) → List (List Window)
    | 0, acc => acc
    | c + 1, acc => rep w c (w :: acc)
  let rec go (q : Nat) : Nat → List (List Window) → List (List Window)
    | 0, acc => acc.reverse
    | m + 1, acc =>
      let k := q &&& 0xf
      let r := q >>> 4
      if k = 0 then
        let c := (r &&& 0x3f) + 1
        let v := (r >>> 6) &&& 0xffff
        go (r >>> 22) m (rep (r103 1 v) c acc)
      else
        go (r >>> (94 * k)) m (r103 k r :: acc)
  go p n []
end Aster71.Tests

namespace Aster71
def mkT (k p : Nat) : Swell.Tiers :=
  ⟨p &&& 0xfffffffffffffffffffffff, (p >>> 92) &&& 0xffffffff, t103 k (p >>> 124)⟩

private def t103D (xb yb n y : Nat) : List (Nat × Nat) :=
  let xm := (1 <<< xb) - 1
  let ym := (1 <<< yb) - 1
  let w := xb + yb
  let rec go (p : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, acc => acc.reverse
    | k + 1, acc =>
      go (p >>> w) k ((p &&& xm, (p >>> xb) &&& ym) :: acc)
  go y n []

private def decTD (ab bb xb yb p : Nat) : Swell.Tiers × Nat :=
  let a := p &&& ((1 <<< ab) - 1)
  let b := (p >>> ab) &&& ((1 <<< bb) - 1)
  let k := (p >>> (ab + bb)) &&& 0xff
  let rest := p >>> (ab + bb + 8)
  (⟨a, b, t103D xb yb k rest⟩, rest >>> ((xb + yb) * k))

def tp103 (ab bb xb yb n p : Nat) : List (Swell.Tiers × Swell.Tiers) :=
  let rec go (q : Nat) : Nat → List (Swell.Tiers × Swell.Tiers) → List (Swell.Tiers × Swell.Tiers)
    | 0, acc => acc.reverse
    | m + 1, acc =>
      let (t1, q1) := decTD ab bb xb yb q
      let (t2, q2) := decTD ab bb xb yb q1
      go q2 m ((t1, t2) :: acc)
  go p n []
end Aster71

namespace Aster71.Swell.Bill

private def isqrtGo (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    let q := Nat.div d x
    if Nat.ble x q then x
    else isqrtGo d fuel (Nat.div (Nat.add x q) 2)

private def isqrtFast (d : ℕ) : ℕ :=
  if Nat.beq d 0 then 0
  else
    let x0 :=
      if Nat.ble d (1 <<< 128) then
        if Nat.ble d (1 <<< 64) then
          if Nat.ble d (1 <<< 32) then
            if Nat.ble d (1 <<< 16) then 1 <<< 8 else 1 <<< 16
          else
            if Nat.ble d (1 <<< 48) then 1 <<< 24 else 1 <<< 32
        else
          if Nat.ble d (1 <<< 96) then
            if Nat.ble d (1 <<< 80) then 1 <<< 40 else 1 <<< 48
          else
            if Nat.ble d (1 <<< 112) then 1 <<< 56 else 1 <<< 64
      else
        if Nat.ble d (1 <<< 192) then
          if Nat.ble d (1 <<< 160) then
            if Nat.ble d (1 <<< 144) then 1 <<< 72 else 1 <<< 80
          else
            if Nat.ble d (1 <<< 176) then 1 <<< 88 else 1 <<< 96
        else
          if Nat.ble d (1 <<< 224) then
            if Nat.ble d (1 <<< 208) then 1 <<< 104 else 1 <<< 112
          else
            if Nat.ble d (1 <<< 240) then 1 <<< 120 else 1 <<< 128
    isqrtGo d 16 x0

private def nodeOKFast (p m1 n t1 t2 e k0 y : ℕ) : Bool :=
  let dy := Nat.sub y k0
  let lhs0 := Nat.mul (Nat.mul 1007 (Nat.add m1 (Nat.mul n y))) dy
  let py2 := Nat.mul (Nat.mul p y) y
  let rhs0 := Nat.mul py2 dy
  Nat.ble (Nat.add (Nat.add lhs0 (Nat.mul t1 y)) 1) rhs0 &&
  Nat.ble (Nat.add (Nat.add (Nat.mul lhs0 e) (Nat.mul (Nat.mul t2 y) y)) 1) (Nat.mul rhs0 e)

private def bsearchY (p m1 n t1 t2 e k0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if Nat.ble hi lo then lo
    else
      let mid := Nat.div (Nat.add lo hi) 2
      if nodeOKFast p m1 n t1 t2 e k0 mid then bsearchY p m1 n t1 t2 e k0 fuel lo mid
      else bsearchY p m1 n t1 t2 e k0 fuel (Nat.add mid 1) hi

private def newtonDown (p m1 n t1 t2 e k0 : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | fuel + 1, y =>
    let dy := Nat.sub y k0
    let sub := Nat.mul 1007 (Nat.add m1 (Nat.mul n y))
    let lhs0 := Nat.mul sub dy
    let py := Nat.mul p y
    let py2 := Nat.mul py y
    let rhs0 := Nat.mul py2 dy
    let gap1 := Nat.sub rhs0 (Nat.add (Nat.add lhs0 (Nat.mul t1 y)) 1)
    let gap2 := Nat.sub (Nat.mul rhs0 e) (Nat.add (Nat.add (Nat.mul lhs0 e) (Nat.mul (Nat.mul t2 y) y)) 1)
    let dgBase := Nat.add (Nat.mul (Nat.sub (Nat.mul 2 py) (Nat.mul 1007 n)) dy) (Nat.sub py2 sub)
    let dg1 := Nat.sub dgBase t1
    let s1 := if Nat.beq dg1 0 then 0 else Nat.div gap1 dg1
    let dg2 := Nat.sub (Nat.mul e dgBase) (Nat.mul (Nat.mul 2 t2) y)
    let s2 := if Nat.beq dg2 0 then 0 else Nat.div gap2 dg2
    let step := if Nat.ble s1 s2 then s1 else s2
    if Nat.beq step 0 then
      let y' := Nat.sub y 1
      if Nat.ble (Nat.add k0 1) y' && nodeOKFast p m1 n t1 t2 e k0 y' then
        newtonDown p m1 n t1 t2 e k0 fuel y'
      else y
    else
      let y' := Nat.sub y step
      if Nat.ble (Nat.add k0 1) y' && nodeOKFast p m1 n t1 t2 e k0 y' then
        newtonDown p m1 n t1 t2 e k0 fuel y'
      else
        bsearchY p m1 n t1 t2 e k0 30 (Nat.add k0 1) y

private def fastStep (p m1 n t1 t2 e hi0 k0 : ℕ) : ℕ → ℕ → ℕ
  | 0, y =>
    if nodeOKFast p m1 n t1 t2 e k0 y then newtonDown p m1 n t1 t2 e k0 8 y
    else bsearchY p m1 n t1 t2 e k0 32 (Nat.add y 1) hi0
  | fuel + 1, y =>
    if nodeOKFast p m1 n t1 t2 e k0 y then newtonDown p m1 n t1 t2 e k0 8 y
    else
      let py2 := Nat.mul (Nat.mul p y) y
      let sub := Nat.mul 1007 (Nat.add m1 (Nat.mul n y))
      if Nat.ble py2 sub then
        fastStep p m1 n t1 t2 e hi0 k0 fuel (Nat.div (Nat.add y hi0) 2)
      else
        let den := Nat.sub py2 sub
        let dy1 := Nat.add (Nat.div (Nat.mul t1 y) den) 1
        let dy2 := Nat.add (Nat.div (Nat.mul (Nat.mul t2 y) y) (Nat.mul e den)) 1
        let dy := if Nat.ble dy1 dy2 then dy2 else dy1
        let ny := Nat.add k0 dy
        let ny' := if Nat.ble ny y then Nat.add y 1 else ny
        fastStep p m1 n t1 t2 e hi0 k0 fuel ny'

private def minYFast (p m1 n t1 t2 e hi0 yBase k : ℕ) : ℕ :=
  let k0 := Nat.mul 1007 k
  let k1 := Nat.add k0 1
  let y0 := if Nat.ble k1 yBase then yBase else k1
  fastStep p m1 n t1 t2 e hi0 k0 3 y0

private def maxCap (a w b u dm z : ℕ) (ps : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | q + 1, acc =>
    let v := Nat.sub (Nat.mul dm z) (discount a w b u z (Nat.add q 3) ps)
    let acc' := if Nat.ble acc v then v else acc
    maxCap a w b u dm z ps q acc'

private def buildSide (b u a w l e p : ℕ) (xs : List ℕ) : Swell.Tiers :=
  let m := Nat.mul (Nat.mul 2 l) (plainBill b u a w)
  let n := Nat.mul l (plainBillRate b u)
  let m1 := Nat.mul 1007 (Nat.add m n)
  let t1 := Nat.mul (Nat.mul 1007 m) 47253
  let t2 := Nat.mul (Nat.mul 1007 m) (hazard u)
  let hi0 := Nat.mul 1007 l
  let B1 := Nat.mul 1007 n
  let C1 := Nat.add (Nat.mul 1007 m1) t1
  let y1 := Nat.add (Nat.div (Nat.add B1 (isqrtFast (Nat.add (Nat.mul B1 B1) (Nat.mul (Nat.mul 4 p) C1)))) (Nat.mul 2 p)) 1
  let B2 := Nat.add (Nat.mul e B1) t2
  let C2 := Nat.mul (Nat.mul e 1007) m1
  let ep := Nat.mul e p
  let y2 := Nat.add (Nat.div (Nat.add B2 (isqrtFast (Nat.add (Nat.mul B2 B2) (Nat.mul (Nat.mul 4 ep) C2)))) (Nat.mul 2 ep)) 1
  let yBase := if Nat.ble y1 y2 then y2 else y1
  let z := minYFast p m1 n t1 t2 e hi0 yBase (Nat.div (Nat.mul u w) 6)
  let ps := xs.map (fun k => (k, minYFast p m1 n t1 t2 e hi0 yBase k))
  let dm := Nat.sub (mass a w) (mass (Nat.sub a b) (Nat.sub w u))
  let cap := maxCap a w b u dm z ps (Nat.sub u 2) 0
  ⟨cap, z, ps⟩

private def decXs (x0b dxb : ℕ) (q : ℕ) : List ℕ × ℕ :=
  let k := q &&& 0xff
  let q1 := q >>> 8
  match k with
  | 0 => ([], q1)
  | m + 1 =>
    let x0 := q1 &&& ((1 <<< x0b) - 1)
    let q2 := q1 >>> x0b
    let dxm := (1 <<< dxb) - 1
    let rec go (rem : ℕ) (cur : ℕ) : ℕ → List ℕ → List ℕ × ℕ
      | 0, acc => (acc.reverse, rem)
      | r + 1, acc =>
        let nxt := Nat.add cur (rem &&& dxm)
        go (rem >>> dxb) nxt r (nxt :: acc)
    go q2 x0 m [x0]

def xTiers (b u c v x y x0b dxb : ℕ) (cs : List Coupon) (packed : ℕ) : List (Swell.Tiers × Swell.Tiers) :=
  let rec go : List Coupon → ℕ → List (Swell.Tiers × Swell.Tiers) → List (Swell.Tiers × Swell.Tiers)
    | [], _, acc => acc.reverse
    | cp :: rest, q, acc =>
      let (xs1, q1) := decXs x0b dxb q
      let (xs2, q2) := decXs x0b dxb q1
      let t1 := buildSide b u cp.a cp.w cp.l cp.block.scale x xs1
      let t2 := buildSide c v cp.a cp.w cp.l cp.block.scale y xs2
      go rest q2 ((t1, t2) :: acc)
  go cs packed []

end Aster71.Swell.Bill
