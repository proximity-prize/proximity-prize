import Mathlib.Tactic

set_option autoImplicit false

namespace Koala6977.Low.Cover

structure Bounds where
  bl : Nat
  jl : Nat
  tl : Nat
  bh : Nat
  jh : Nat
  th : Nat
deriving Inhabited

def Fits (v : Bounds) (b j t : Nat) : Prop :=
  v.bl ≤ b ∧ b ≤ v.bh ∧ v.jl ≤ j ∧ j ≤ v.jh ∧ v.tl ≤ t ∧ t ≤ v.th

def persMax : Nat → Nat
  | 3 => 38 | 4 => 35 | 5 => 32 | 6 => 29 | 7 => 25 | 8 => 21 | 9 => 15 | 10 => 7 | _ => 0

def persistent (b j t : Nat) : Bool :=
  (1 ≤ t && t ≤ 3 && 3*t ≤ j && j ≤ 10) && b ≤ persMax j

def firstB (j t : Nat) : Nat :=
  if t ≤ 3 && j ≤ 10 then max ((j-t+1)/2) (persMax j+1) else (j-t+1)/2

theorem firstB_le {b j t : Nat} (ht : 1 ≤ t) (hj : 3*t ≤ j) (h : j ≤ 2*b+t)
    (hp : persistent b j t = false) : firstB j t ≤ b := by
  simp only [persistent, ht,hj,decide_true,Bool.true_and,Bool.and_assoc] at hp
  unfold firstB
  split_ifs with hc
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    simp [hc.1,hc.2] at hp
    omega
  · omega

/-- Each pair stores the inclusive end of a horizontal interval and its leaf. -/
def checkRow (table : Nat → Bounds) (j t hi : Nat) : Nat → List (Nat × Nat) → Bool
  | lo, [] => hi < lo
  | lo, (last,tag)::xs =>
    let v := table tag
    (tag < 2295 && lo ≤ last && v.bl ≤ lo && last ≤ v.bh && v.jl ≤ j && j ≤ v.jh && v.tl ≤ t && t ≤ v.th) &&
    checkRow table j t hi (last+1) xs

theorem checkRow_sound {table : Nat → Bounds} {j t hi lo b : Nat} {xs : List (Nat × Nat)}
    (h : checkRow table j t hi lo xs = true) (hb : lo ≤ b) (hb' : b ≤ hi) :
    ∃ tag, tag < 2295 ∧ Fits (table tag) b j t := by
  induction xs generalizing lo with
  | nil => simp [checkRow] at h;omega
  | cons p xs ih =>
    rcases p with ⟨last,tag⟩
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hp : b ≤ last
    · exact ⟨tag,by omega,by unfold Fits;omega⟩
    · exact ih h.2 (by omega)

def checkJ (table : Nat → Bounds) (rows : Nat → Nat → List (Nat × Nat)) (j t : Nat) : Bool :=
  if j < 3*t then true else checkRow table j t (534-5*j-9*t) (firstB j t) (rows t j)

def checkT (table : Nat → Bounds) (rows : Nat → Nat → List (Nat × Nat)) (t : Nat) : Bool :=
  (List.range ((534-9*t)/5+1)).all (fun j => checkJ table rows j t)

theorem cover {table : Nat → Bounds} {rows : Nat → Nat → List (Nat × Nat)}
    (h : ∀ t, 1 ≤ t → t ≤ 21 → checkT table rows t = true)
    {b j t : Nat} (ht : 1 ≤ t) (hj : 3*t ≤ j) (hb : j ≤ 2*b+t)
    (hw : b+5*j+9*t ≤ 534) (hp : persistent b j t = false) :
    ∃ tag, tag < 2295 ∧ Fits (table tag) b j t := by
  have h' := List.all_eq_true.mp (h t ht (by omega)) j (List.mem_range.mpr (by omega))
  simp only [checkJ,if_neg (not_lt_of_ge hj)] at h'
  exact checkRow_sound h' (firstB_le ht hj hb hp) (by omega)

end Koala6977.Low.Cover

namespace Koala6977.Low.Cover
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
set_option Elab.async false

def boxes0 (i : Nat) : Bounds :=
  (bif Nat.ble i 15 then (bif Nat.ble i 7 then (bif Nat.ble i 3 then (bif Nat.ble i 1 then (bif Nat.ble i 0 then ⟨84,24,1,91,25,2⟩ else ⟨183,57,3,197,60,4⟩) else (bif Nat.ble i 2 then ⟨243,45,3,257,49,4⟩ else ⟨195,45,7,210,49,8⟩)) else (bif Nat.ble i 5 then (bif Nat.ble i 4 then ⟨44,45,7,70,49,8⟩ else ⟨76,26,1,83,26,2⟩) else (bif Nat.ble i 6 then ⟨94,50,4,108,55,6⟩ else ⟨29,68,10,52,72,11⟩))) else (bif Nat.ble i 11 then (bif Nat.ble i 9 then (bif Nat.ble i 8 then ⟨86,45,7,100,49,8⟩ else ⟨131,21,3,146,26,4⟩) else (bif Nat.ble i 10 then ⟨93,55,12,107,59,13⟩ else ⟨115,60,12,126,62,13⟩)) else (bif Nat.ble i 13 then (bif Nat.ble i 12 then ⟨195,33,3,210,38,4⟩ else ⟨227,43,9,238,45,10⟩) else (bif Nat.ble i 14 then ⟨20,50,10,34,55,11⟩ else ⟨116,33,9,130,38,10⟩)))) else (bif Nat.ble i 23 then (bif Nat.ble i 19 then (bif Nat.ble i 17 then (bif Nat.ble i 16 then ⟨22,62,17,34,66,19⟩ else ⟨179,27,5,194,32,6⟩) else (bif Nat.ble i 18 then ⟨54,65,1,78,67,3⟩ else ⟨48,57,19,62,61,20⟩)) else (bif Nat.ble i 21 then (bif Nat.ble i 20 then ⟨258,29,1,288,32,3⟩ else ⟨227,27,9,242,32,10⟩) else (bif Nat.ble i 22 then ⟨153,61,1,167,63,4⟩ else ⟨50,30,3,56,32,4⟩))) else (bif Nat.ble i 27 then (bif Nat.ble i 25 then (bif Nat.ble i 24 then ⟨124,56,10,137,61,11⟩ else ⟨243,45,5,257,47,7⟩) else (bif Nat.ble i 26 then ⟨86,39,3,100,44,4⟩ else ⟨57,30,1,63,31,2⟩)) else (bif Nat.ble i 29 then (bif Nat.ble i 28 then ⟨109,50,7,123,55,9⟩ else ⟨28,62,4,53,64,6⟩) else (bif Nat.ble i 30 then ⟨131,45,3,146,49,4⟩ else ⟨65,50,4,78,55,6⟩)))))

def boxes1 (i : Nat) : Bounds :=
  (bif Nat.ble i 47 then (bif Nat.ble i 39 then (bif Nat.ble i 35 then (bif Nat.ble i 33 then (bif Nat.ble i 32 then ⟨78,65,12,89,69,14⟩ else ⟨179,39,13,194,44,14⟩) else (bif Nat.ble i 34 then ⟨78,55,12,92,59,13⟩ else ⟨51,62,12,64,67,14⟩)) else (bif Nat.ble i 37 then (bif Nat.ble i 36 then ⟨93,50,14,107,54,15⟩ else ⟨163,33,9,178,38,10⟩) else (bif Nat.ble i 38 then ⟨108,54,16,120,56,17⟩ else ⟨322,16,5,353,28,8⟩))) else (bif Nat.ble i 43 then (bif Nat.ble i 41 then (bif Nat.ble i 40 then ⟨86,85,1,100,87,2⟩ else ⟨274,29,7,288,32,9⟩) else (bif Nat.ble i 42 then ⟨138,61,5,152,63,6⟩ else ⟨79,68,10,104,72,11⟩)) else (bif Nat.ble i 45 then (bif Nat.ble i 44 then ⟨53,24,1,67,26,2⟩ else ⟨195,45,3,210,49,4⟩) else (bif Nat.ble i 46 then ⟨68,21,1,83,23,2⟩ else ⟨101,27,1,115,29,2⟩)))) else (bif Nat.ble i 55 then (bif Nat.ble i 51 then (bif Nat.ble i 49 then (bif Nat.ble i 48 then ⟨56,39,9,69,44,10⟩ else ⟨91,60,12,102,64,14⟩) else (bif Nat.ble i 50 then ⟨108,50,12,122,54,13⟩ else ⟨65,62,12,77,67,14⟩)) else (bif Nat.ble i 53 then (bif Nat.ble i 52 then ⟨51,62,15,77,67,16⟩ else ⟨258,33,7,288,35,9⟩) else (bif Nat.ble i 54 then ⟨86,45,11,100,49,12⟩ else ⟨47,62,17,59,66,19⟩))) else (bif Nat.ble i 59 then (bif Nat.ble i 57 then (bif Nat.ble i 56 then ⟨305,29,7,319,32,9⟩ else ⟨183,61,1,197,63,4⟩) else (bif Nat.ble i 58 then ⟨138,57,5,152,60,6⟩ else ⟨183,54,5,197,56,6⟩)) else (bif Nat.ble i 61 then (bif Nat.ble i 60 then ⟨51,50,4,64,55,6⟩ else ⟨86,73,5,105,76,6⟩) else (bif Nat.ble i 62 then ⟨116,15,1,130,20,2⟩ else ⟨30,68,7,52,72,9⟩)))))

def boxes2 (i : Nat) : Bounds :=
  (bif Nat.ble i 79 then (bif Nat.ble i 71 then (bif Nat.ble i 67 then (bif Nat.ble i 65 then (bif Nat.ble i 64 then ⟨94,27,1,100,29,2⟩ else ⟨70,85,1,85,88,4⟩) else (bif Nat.ble i 66 then ⟨50,33,1,56,35,2⟩ else ⟨219,53,5,224,54,5⟩)) else (bif Nat.ble i 69 then (bif Nat.ble i 68 then ⟨94,50,10,108,55,11⟩ else ⟨320,33,1,335,35,4⟩) else (bif Nat.ble i 70 then ⟨101,27,9,115,32,10⟩ else ⟨211,39,12,226,43,13⟩))) else (bif Nat.ble i 75 then (bif Nat.ble i 73 then (bif Nat.ble i 72 then ⟨195,33,11,210,38,12⟩ else ⟨138,50,15,149,52,16⟩) else (bif Nat.ble i 74 then ⟨78,55,18,92,58,19⟩ else ⟨70,89,1,80,91,2⟩)) else (bif Nat.ble i 77 then (bif Nat.ble i 76 then ⟨220,57,1,240,61,3⟩ else ⟨153,50,5,167,53,8⟩) else (bif Nat.ble i 78 then ⟨155,64,3,171,67,4⟩ else ⟨68,26,1,75,26,2⟩)))) else (bif Nat.ble i 87 then (bif Nat.ble i 83 then (bif Nat.ble i 81 then (bif Nat.ble i 80 then ⟨124,50,7,137,55,9⟩ else ⟨155,50,9,170,53,12⟩) else (bif Nat.ble i 82 then ⟨29,73,13,40,77,15⟩ else ⟨116,15,3,130,20,4⟩)) else (bif Nat.ble i 85 then (bif Nat.ble i 84 then ⟨287,42,1,301,47,2⟩ else ⟨131,27,5,146,32,6⟩) else (bif Nat.ble i 86 then ⟨116,45,5,130,49,6⟩ else ⟨27,62,7,52,64,9⟩))) else (bif Nat.ble i 91 then (bif Nat.ble i 89 then (bif Nat.ble i 88 then ⟨39,68,12,50,72,14⟩ else ⟨26,68,15,50,72,16⟩) else (bif Nat.ble i 90 then ⟨20,45,5,43,49,6⟩ else ⟨41,73,13,52,75,14⟩)) else (bif Nat.ble i 93 then (bif Nat.ble i 92 then ⟨211,33,3,226,38,4⟩ else ⟨70,39,9,85,44,10⟩) else (bif Nat.ble i 94 then ⟨131,33,9,146,38,10⟩ else ⟨50,50,10,64,55,11⟩)))))

def boxes3 (i : Nat) : Bounds :=
  (bif Nat.ble i 111 then (bif Nat.ble i 103 then (bif Nat.ble i 99 then (bif Nat.ble i 97 then (bif Nat.ble i 96 then ⟨179,27,1,194,32,2⟩ else ⟨243,33,1,257,38,2⟩) else (bif Nat.ble i 98 then ⟨243,50,1,257,53,4⟩ else ⟨124,68,1,137,72,3⟩)) else (bif Nat.ble i 101 then (bif Nat.ble i 100 then ⟨109,65,7,123,67,9⟩ else ⟨57,27,1,63,28,2⟩) else (bif Nat.ble i 102 then ⟨171,54,9,183,56,10⟩ else ⟨79,56,4,93,61,6⟩))) else (bif Nat.ble i 107 then (bif Nat.ble i 105 then (bif Nat.ble i 104 then ⟨42,36,3,56,38,4⟩ else ⟨101,45,3,115,49,4⟩) else (bif Nat.ble i 106 then ⟨108,55,12,122,59,13⟩ else ⟨43,68,4,54,72,6⟩)) else (bif Nat.ble i 109 then (bif Nat.ble i 108 then ⟨79,56,10,93,61,11⟩ else ⟨23,62,15,36,67,16⟩) else (bif Nat.ble i 110 then ⟨227,33,5,242,38,6⟩ else ⟨27,56,1,50,58,3⟩)))) else (bif Nat.ble i 119 then (bif Nat.ble i 115 then (bif Nat.ble i 113 then (bif Nat.ble i 112 then ⟨101,45,15,115,49,16⟩ else ⟨78,55,16,92,59,17⟩) else (bif Nat.ble i 114 then ⟨116,33,11,130,38,12⟩ else ⟨336,33,1,350,35,3⟩)) else (bif Nat.ble i 117 then (bif Nat.ble i 116 then ⟨227,27,5,242,32,8⟩ else ⟨32,73,9,58,78,10⟩) else (bif Nat.ble i 118 then ⟨64,27,3,70,28,4⟩ else ⟨79,30,1,85,32,2⟩))) else (bif Nat.ble i 123 then (bif Nat.ble i 121 then (bif Nat.ble i 120 then ⟨79,50,4,93,55,6⟩ else ⟨68,24,1,75,25,2⟩) else (bif Nat.ble i 122 then ⟨116,39,7,130,44,8⟩ else ⟨86,39,5,100,41,6⟩)) else (bif Nat.ble i 125 then (bif Nat.ble i 124 then ⟨147,45,9,162,49,10⟩ else ⟨61,79,7,76,82,8⟩) else (bif Nat.ble i 126 then ⟨243,33,5,257,38,6⟩ else ⟨70,33,9,85,38,10⟩)))))

def boxes4 (i : Nat) : Bounds :=
  (bif Nat.ble i 143 then (bif Nat.ble i 135 then (bif Nat.ble i 131 then (bif Nat.ble i 129 then (bif Nat.ble i 128 then ⟨70,33,11,85,38,12⟩ else ⟨147,39,9,162,44,10⟩) else (bif Nat.ble i 130 then ⟨71,45,5,85,49,6⟩ else ⟨78,55,14,92,59,15⟩)) else (bif Nat.ble i 133 then (bif Nat.ble i 132 then ⟨101,33,11,115,38,12⟩ else ⟨179,33,11,194,38,12⟩) else (bif Nat.ble i 134 then ⟨21,62,20,44,66,21⟩ else ⟨39,79,1,61,84,2⟩))) else (bif Nat.ble i 139 then (bif Nat.ble i 137 then (bif Nat.ble i 136 then ⟨213,54,1,227,56,4⟩ else ⟨183,54,7,197,56,8⟩) else (bif Nat.ble i 138 then ⟨168,54,5,182,56,6⟩ else ⟨172,64,3,187,67,4⟩)) else (bif Nat.ble i 141 then (bif Nat.ble i 140 then ⟨243,39,3,257,44,4⟩ else ⟨138,61,9,148,63,10⟩) else (bif Nat.ble i 142 then ⟨228,50,1,242,53,2⟩ else ⟨243,39,7,257,44,8⟩)))) else (bif Nat.ble i 151 then (bif Nat.ble i 147 then (bif Nat.ble i 145 then (bif Nat.ble i 144 then ⟨305,36,1,319,41,3⟩ else ⟨147,45,5,162,49,6⟩) else (bif Nat.ble i 146 then ⟨138,50,13,152,55,14⟩ else ⟨94,27,3,100,29,4⟩)) else (bif Nat.ble i 149 then (bif Nat.ble i 148 then ⟨243,48,5,249,49,5⟩ else ⟨123,50,14,137,54,15⟩) else (bif Nat.ble i 150 then ⟨42,45,11,69,49,12⟩ else ⟨101,33,9,115,38,10⟩))) else (bif Nat.ble i 155 then (bif Nat.ble i 153 then (bif Nat.ble i 152 then ⟨70,39,11,85,44,12⟩ else ⟨20,57,17,33,61,18⟩) else (bif Nat.ble i 154 then ⟨320,39,1,330,41,2⟩ else ⟨243,27,1,257,32,4⟩)) else (bif Nat.ble i 157 then (bif Nat.ble i 156 then ⟨56,85,1,69,90,2⟩ else ⟨138,71,1,154,74,4⟩) else (bif Nat.ble i 158 then ⟨219,50,5,229,52,7⟩ else ⟨183,50,5,197,53,6⟩)))))

def boxes5 (i : Nat) : Bounds :=
  (bif Nat.ble i 175 then (bif Nat.ble i 167 then (bif Nat.ble i 163 then (bif Nat.ble i 161 then (bif Nat.ble i 160 then ⟨168,57,7,182,58,8⟩ else ⟨211,45,7,226,49,8⟩) else (bif Nat.ble i 162 then ⟨131,39,5,146,44,6⟩ else ⟨172,64,1,188,67,2⟩)) else (bif Nat.ble i 165 then (bif Nat.ble i 164 then ⟨79,30,3,85,32,4⟩ else ⟨16,33,1,41,35,2⟩) else (bif Nat.ble i 166 then ⟨116,39,5,130,44,6⟩ else ⟨163,33,3,178,38,4⟩))) else (bif Nat.ble i 171 then (bif Nat.ble i 169 then (bif Nat.ble i 168 then ⟨131,27,3,146,32,4⟩ else ⟨163,39,13,178,44,14⟩) else (bif Nat.ble i 170 then ⟨28,65,7,52,67,9⟩ else ⟨101,45,9,115,49,10⟩)) else (bif Nat.ble i 173 then (bif Nat.ble i 172 then ⟨211,33,5,226,38,6⟩ else ⟨78,50,16,92,54,18⟩) else (bif Nat.ble i 174 then ⟨195,27,3,210,32,4⟩ else ⟨163,27,7,178,32,8⟩)))) else (bif Nat.ble i 183 then (bif Nat.ble i 179 then (bif Nat.ble i 177 then (bif Nat.ble i 176 then ⟨243,27,5,257,32,8⟩ else ⟨155,68,1,171,70,4⟩) else (bif Nat.ble i 178 then ⟨153,57,5,167,60,6⟩ else ⟨109,56,4,123,61,6⟩)) else (bif Nat.ble i 181 then (bif Nat.ble i 180 then ⟨84,21,3,91,23,4⟩ else ⟨138,50,9,154,53,12⟩) else (bif Nat.ble i 182 then ⟨84,21,1,91,23,2⟩ else ⟨163,45,9,178,49,10⟩))) else (bif Nat.ble i 187 then (bif Nat.ble i 185 then (bif Nat.ble i 184 then ⟨228,54,3,237,55,4⟩ else ⟨27,68,12,38,72,14⟩) else (bif Nat.ble i 186 then ⟨179,45,11,194,49,12⟩ else ⟨71,39,7,85,41,8⟩)) else (bif Nat.ble i 189 then (bif Nat.ble i 188 then ⟨101,45,7,115,49,8⟩ else ⟨45,42,3,70,44,4⟩) else (bif Nat.ble i 190 then ⟨86,39,9,100,44,10⟩ else ⟨131,39,9,146,44,10⟩)))))

def boxes6 (i : Nat) : Bounds :=
  (bif Nat.ble i 207 then (bif Nat.ble i 199 then (bif Nat.ble i 195 then (bif Nat.ble i 193 then (bif Nat.ble i 192 then ⟨65,56,10,78,61,11⟩ else ⟨86,42,5,100,44,6⟩) else (bif Nat.ble i 194 then ⟨116,39,13,130,44,14⟩ else ⟨60,62,17,71,64,18⟩)) else (bif Nat.ble i 197 then (bif Nat.ble i 196 then ⟨227,27,1,242,32,2⟩ else ⟨147,21,1,162,26,2⟩) else (bif Nat.ble i 198 then ⟨61,73,1,85,78,2⟩ else ⟨116,21,3,130,26,4⟩))) else (bif Nat.ble i 203 then (bif Nat.ble i 201 then (bif Nat.ble i 200 then ⟨37,79,5,60,84,6⟩ else ⟨33,73,7,59,78,8⟩) else (bif Nat.ble i 202 then ⟨155,54,9,170,56,12⟩ else ⟨94,62,10,108,67,11⟩)) else (bif Nat.ble i 205 then (bif Nat.ble i 204 then ⟨79,62,7,93,67,9⟩ else ⟨195,39,3,210,44,4⟩) else (bif Nat.ble i 206 then ⟨47,79,9,58,81,10⟩ else ⟨147,33,5,162,38,6⟩)))) else (bif Nat.ble i 215 then (bif Nat.ble i 211 then (bif Nat.ble i 209 then (bif Nat.ble i 208 then ⟨116,27,7,130,32,8⟩ else ⟨86,45,9,100,49,10⟩) else (bif Nat.ble i 210 then ⟨243,33,9,257,38,10⟩ else ⟨70,45,9,85,49,10⟩)) else (bif Nat.ble i 213 then (bif Nat.ble i 212 then ⟨101,45,13,115,49,14⟩ else ⟨101,39,13,115,44,14⟩) else (bif Nat.ble i 214 then ⟨211,27,5,226,32,6⟩ else ⟨183,57,5,197,60,6⟩))) else (bif Nat.ble i 219 then (bif Nat.ble i 217 then (bif Nat.ble i 216 then ⟨94,62,7,108,67,9⟩ else ⟨213,50,3,227,53,4⟩) else (bif Nat.ble i 218 then ⟨138,50,5,152,53,8⟩ else ⟨84,24,3,91,26,4⟩)) else (bif Nat.ble i 221 then (bif Nat.ble i 220 then ⟨71,39,5,85,44,6⟩ else ⟨79,68,4,93,72,6⟩) else (bif Nat.ble i 222 then ⟨79,68,7,93,72,9⟩ else ⟨42,30,1,49,32,2⟩)))))

def boxes7 (i : Nat) : Bounds :=
  (bif Nat.ble i 239 then (bif Nat.ble i 231 then (bif Nat.ble i 227 then (bif Nat.ble i 225 then (bif Nat.ble i 224 then ⟨100,24,3,115,26,4⟩ else ⟨21,50,7,35,52,9⟩) else (bif Nat.ble i 226 then ⟨101,39,7,115,44,8⟩ else ⟨64,33,1,70,35,2⟩)) else (bif Nat.ble i 229 then (bif Nat.ble i 228 then ⟨74,73,9,88,75,10⟩ else ⟨131,33,5,146,38,6⟩) else (bif Nat.ble i 230 then ⟨274,36,7,288,39,8⟩ else ⟨42,45,9,69,49,10⟩))) else (bif Nat.ble i 235 then (bif Nat.ble i 233 then (bif Nat.ble i 232 then ⟨79,50,10,93,55,11⟩ else ⟨101,45,11,115,49,12⟩) else (bif Nat.ble i 234 then ⟨34,57,17,47,61,20⟩ else ⟨243,27,9,257,32,10⟩)) else (bif Nat.ble i 237 then (bif Nat.ble i 236 then ⟨70,45,15,85,49,16⟩ else ⟨322,16,1,384,28,4⟩) else (bif Nat.ble i 238 then ⟨211,33,1,226,38,2⟩ else ⟨198,57,4,213,60,5⟩)))) else (bif Nat.ble i 247 then (bif Nat.ble i 243 then (bif Nat.ble i 241 then (bif Nat.ble i 240 then ⟨138,54,5,152,56,8⟩ else ⟨138,57,7,152,60,8⟩) else (bif Nat.ble i 242 then ⟨44,45,5,70,49,6⟩ else ⟨121,68,7,131,70,8⟩)) else (bif Nat.ble i 245 then (bif Nat.ble i 244 then ⟨258,48,1,271,53,2⟩ else ⟨71,27,7,85,32,8⟩) else (bif Nat.ble i 246 then ⟨79,62,10,93,67,11⟩ else ⟨123,55,12,137,59,13⟩))) else (bif Nat.ble i 251 then (bif Nat.ble i 249 then (bif Nat.ble i 248 then ⟨57,36,3,70,38,4⟩ else ⟨86,45,5,100,49,6⟩) else (bif Nat.ble i 250 then ⟨30,65,4,53,67,6⟩ else ⟨163,39,7,178,44,8⟩)) else (bif Nat.ble i 253 then (bif Nat.ble i 252 then ⟨116,39,9,130,44,10⟩ else ⟨93,55,14,107,59,15⟩) else (bif Nat.ble i 254 then ⟨227,33,11,242,38,12⟩ else ⟨35,56,12,47,61,14⟩)))))

def boxes8 (i : Nat) : Bounds :=
  (bif Nat.ble i 271 then (bif Nat.ble i 263 then (bif Nat.ble i 259 then (bif Nat.ble i 257 then (bif Nat.ble i 256 then ⟨50,56,10,64,61,11⟩ else ⟨198,54,5,208,56,7⟩) else (bif Nat.ble i 258 then ⟨17,36,1,41,38,2⟩ else ⟨36,79,7,60,84,8⟩)) else (bif Nat.ble i 261 then (bif Nat.ble i 260 then ⟨198,54,3,212,56,4⟩ else ⟨71,30,3,78,32,4⟩) else (bif Nat.ble i 262 then ⟨71,27,3,78,28,4⟩ else ⟨41,85,3,55,90,4⟩))) else (bif Nat.ble i 267 then (bif Nat.ble i 265 then (bif Nat.ble i 264 then ⟨61,79,5,85,84,6⟩ else ⟨37,50,4,50,55,6⟩) else (bif Nat.ble i 266 then ⟨147,27,5,162,32,6⟩ else ⟨155,71,1,170,74,2⟩)) else (bif Nat.ble i 269 then (bif Nat.ble i 268 then ⟨76,24,2,83,25,2⟩ else ⟨50,50,7,64,55,9⟩) else (bif Nat.ble i 270 then ⟨78,60,15,99,64,17⟩ else ⟨86,39,7,100,44,8⟩)))) else (bif Nat.ble i 279 then (bif Nat.ble i 275 then (bif Nat.ble i 273 then (bif Nat.ble i 272 then ⟨25,59,7,49,61,9⟩ else ⟨22,53,7,35,55,9⟩) else (bif Nat.ble i 274 then ⟨63,56,12,77,61,14⟩ else ⟨18,50,12,32,55,14⟩)) else (bif Nat.ble i 277 then (bif Nat.ble i 276 then ⟨86,39,13,100,44,14⟩ else ⟨302,42,1,315,44,2⟩) else (bif Nat.ble i 278 then ⟨64,30,3,70,32,4⟩ else ⟨86,33,5,100,38,6⟩))) else (bif Nat.ble i 283 then (bif Nat.ble i 281 then (bif Nat.ble i 280 then ⟨86,73,3,111,78,4⟩ else ⟨31,73,11,44,78,12⟩) else (bif Nat.ble i 282 then ⟨94,56,7,108,61,9⟩ else ⟨71,45,3,85,49,4⟩)) else (bif Nat.ble i 285 then (bif Nat.ble i 284 then ⟨109,65,10,119,67,11⟩ else ⟨101,27,3,115,29,4⟩) else (bif Nat.ble i 286 then ⟨53,68,10,78,72,11⟩ else ⟨163,39,9,178,44,10⟩)))))

def boxes9 (i : Nat) : Bounds :=
  (bif Nat.ble i 303 then (bif Nat.ble i 295 then (bif Nat.ble i 291 then (bif Nat.ble i 289 then (bif Nat.ble i 288 then ⟨179,39,11,194,44,12⟩ else ⟨116,42,3,130,44,4⟩) else (bif Nat.ble i 290 then ⟨38,62,12,50,67,14⟩ else ⟨59,73,11,70,75,12⟩)) else (bif Nat.ble i 293 then (bif Nat.ble i 292 then ⟨57,32,1,63,32,2⟩ else ⟨116,45,13,130,49,14⟩) else (bif Nat.ble i 294 then ⟨131,33,11,146,38,12⟩ else ⟨30,62,1,53,64,3⟩))) else (bif Nat.ble i 299 then (bif Nat.ble i 297 then (bif Nat.ble i 296 then ⟨138,68,1,154,70,4⟩ else ⟨124,56,4,137,61,6⟩) else (bif Nat.ble i 298 then ⟨168,61,3,182,63,4⟩ else ⟨179,45,3,194,49,4⟩)) else (bif Nat.ble i 301 then (bif Nat.ble i 300 then ⟨101,45,5,115,49,6⟩ else ⟨211,39,7,226,44,8⟩) else (bif Nat.ble i 302 then ⟨147,45,7,162,49,8⟩ else ⟨31,68,4,42,72,6⟩)))) else (bif Nat.ble i 311 then (bif Nat.ble i 307 then (bif Nat.ble i 305 then (bif Nat.ble i 304 then ⟨42,33,1,49,35,2⟩ else ⟨53,68,7,65,72,9⟩) else (bif Nat.ble i 306 then ⟨227,39,9,242,42,12⟩ else ⟨304,36,4,318,38,5⟩)) else (bif Nat.ble i 309 then (bif Nat.ble i 308 then ⟨153,50,13,167,52,14⟩ else ⟨258,33,4,288,35,6⟩) else (bif Nat.ble i 310 then ⟨31,65,1,53,67,3⟩ else ⟨93,55,16,107,59,18⟩))) else (bif Nat.ble i 315 then (bif Nat.ble i 313 then (bif Nat.ble i 312 then ⟨195,33,9,210,38,10⟩ else ⟨63,50,12,77,55,14⟩) else (bif Nat.ble i 314 then ⟨198,57,1,219,60,3⟩ else ⟨168,57,3,182,60,4⟩)) else (bif Nat.ble i 317 then (bif Nat.ble i 316 then ⟨138,64,5,153,67,6⟩ else ⟨228,50,3,242,53,4⟩) else (bif Nat.ble i 318 then ⟨79,27,1,85,28,2⟩ else ⟨86,77,5,104,80,7⟩)))))

def boxes10 (i : Nat) : Bounds :=
  (bif Nat.ble i 335 then (bif Nat.ble i 327 then (bif Nat.ble i 323 then (bif Nat.ble i 321 then (bif Nat.ble i 320 then ⟨179,33,3,194,38,4⟩ else ⟨258,36,7,273,41,8⟩) else (bif Nat.ble i 322 then ⟨147,39,7,162,44,8⟩ else ⟨64,27,2,70,28,2⟩)) else (bif Nat.ble i 325 then (bif Nat.ble i 324 then ⟨131,27,7,146,32,8⟩ else ⟨138,75,1,150,77,2⟩) else (bif Nat.ble i 326 then ⟨131,45,15,146,49,16⟩ else ⟨243,33,11,257,38,12⟩))) else (bif Nat.ble i 331 then (bif Nat.ble i 329 then (bif Nat.ble i 328 then ⟨211,27,3,226,32,4⟩ else ⟨51,68,14,68,71,15⟩) else (bif Nat.ble i 330 then ⟨63,51,17,77,56,18⟩ else ⟨366,29,1,380,31,2⟩)) else (bif Nat.ble i 333 then (bif Nat.ble i 332 then ⟨305,29,4,319,32,6⟩ else ⟨67,68,1,78,72,3⟩) else (bif Nat.ble i 334 then ⟨106,73,5,124,76,7⟩ else ⟨109,56,7,123,61,9⟩)))) else (bif Nat.ble i 343 then (bif Nat.ble i 339 then (bif Nat.ble i 337 then (bif Nat.ble i 336 then ⟨124,59,7,137,61,9⟩ else ⟨94,68,7,108,72,9⟩) else (bif Nat.ble i 338 then ⟨209,54,5,218,56,6⟩ else ⟨94,62,4,108,67,6⟩)) else (bif Nat.ble i 341 then (bif Nat.ble i 340 then ⟨94,56,4,108,61,6⟩ else ⟨116,27,3,130,32,4⟩) else (bif Nat.ble i 342 then ⟨86,79,3,108,84,4⟩ else ⟨57,29,1,63,29,2⟩))) else (bif Nat.ble i 347 then (bif Nat.ble i 345 then (bif Nat.ble i 344 then ⟨56,85,3,69,90,4⟩ else ⟨62,79,3,85,84,4⟩) else (bif Nat.ble i 346 then ⟨179,39,7,194,44,8⟩ else ⟨116,45,7,130,49,8⟩)) else (bif Nat.ble i 349 then (bif Nat.ble i 348 then ⟨86,36,3,100,38,4⟩ else ⟨19,45,7,43,49,8⟩) else (bif Nat.ble i 350 then ⟨108,50,14,122,54,15⟩ else ⟨25,56,4,50,58,6⟩)))))

def boxes11 (i : Nat) : Bounds :=
  (bif Nat.ble i 367 then (bif Nat.ble i 359 then (bif Nat.ble i 355 then (bif Nat.ble i 353 then (bif Nat.ble i 352 then ⟨37,62,15,50,67,16⟩ else ⟨35,62,17,46,66,19⟩) else (bif Nat.ble i 354 then ⟨48,56,12,62,61,14⟩ else ⟨258,29,4,288,32,6⟩)) else (bif Nat.ble i 357 then (bif Nat.ble i 356 then ⟨57,91,1,69,93,2⟩ else ⟨44,39,5,70,44,6⟩) else (bif Nat.ble i 358 then ⟨138,64,7,151,66,8⟩ else ⟨153,54,5,167,56,6⟩))) else (bif Nat.ble i 363 then (bif Nat.ble i 361 then (bif Nat.ble i 360 then ⟨109,62,7,123,64,9⟩ else ⟨183,50,7,197,53,8⟩) else (bif Nat.ble i 362 then ⟨171,50,9,187,53,12⟩ else ⟨289,36,4,303,41,6⟩)) else (bif Nat.ble i 365 then (bif Nat.ble i 364 then ⟨79,62,4,93,67,6⟩ else ⟨103,60,12,114,64,14⟩) else (bif Nat.ble i 366 then ⟨71,36,3,85,38,4⟩ else ⟨35,73,3,60,78,4⟩)))) else (bif Nat.ble i 375 then (bif Nat.ble i 371 then (bif Nat.ble i 369 then (bif Nat.ble i 368 then ⟨51,56,4,64,61,6⟩ else ⟨18,45,9,41,49,10⟩) else (bif Nat.ble i 370 then ⟨116,24,1,130,26,2⟩ else ⟨65,56,4,78,61,6⟩)) else (bif Nat.ble i 373 then (bif Nat.ble i 372 then ⟨211,33,7,226,38,8⟩ else ⟨63,56,15,77,61,16⟩) else (bif Nat.ble i 374 then ⟨147,33,7,162,38,8⟩ else ⟨86,39,11,100,44,12⟩))) else (bif Nat.ble i 379 then (bif Nat.ble i 377 then (bif Nat.ble i 376 then ⟨179,27,3,194,32,4⟩ else ⟨258,42,5,279,46,7⟩) else (bif Nat.ble i 378 then ⟨198,50,5,218,53,6⟩ else ⟨138,61,7,152,63,8⟩)) else (bif Nat.ble i 381 then (bif Nat.ble i 380 then ⟨112,73,1,137,78,2⟩ else ⟨45,73,11,58,78,12⟩) else (bif Nat.ble i 382 then ⟨59,73,9,73,78,10⟩ else ⟨101,30,3,115,32,4⟩)))))

def boxes12 (i : Nat) : Bounds :=
  (bif Nat.ble i 399 then (bif Nat.ble i 391 then (bif Nat.ble i 387 then (bif Nat.ble i 385 then (bif Nat.ble i 384 then ⟨42,36,1,56,38,2⟩ else ⟨195,45,11,210,48,12⟩) else (bif Nat.ble i 386 then ⟨131,45,13,146,49,14⟩ else ⟨54,65,4,78,67,6⟩)) else (bif Nat.ble i 389 then (bif Nat.ble i 388 then ⟨21,56,12,34,61,14⟩ else ⟨101,39,11,115,44,12⟩) else (bif Nat.ble i 390 then ⟨78,50,14,92,54,15⟩ else ⟨86,45,13,100,49,14⟩))) else (bif Nat.ble i 395 then (bif Nat.ble i 393 then (bif Nat.ble i 392 then ⟨138,57,9,153,60,12⟩ else ⟨16,36,3,28,38,4⟩) else (bif Nat.ble i 394 then ⟨109,56,10,123,61,11⟩ else ⟨153,54,7,167,56,8⟩)) else (bif Nat.ble i 397 then (bif Nat.ble i 396 then ⟨230,50,5,239,51,6⟩ else ⟨131,39,3,146,44,4⟩) else (bif Nat.ble i 398 then ⟨147,27,3,162,32,4⟩ else ⟨179,39,5,194,44,6⟩)))) else (bif Nat.ble i 407 then (bif Nat.ble i 403 then (bif Nat.ble i 401 then (bif Nat.ble i 400 then ⟨179,39,9,194,44,10⟩ else ⟨131,39,7,146,44,8⟩) else (bif Nat.ble i 402 then ⟨71,45,7,85,49,8⟩ else ⟨163,45,13,177,49,15⟩)) else (bif Nat.ble i 405 then (bif Nat.ble i 404 then ⟨79,29,1,85,29,2⟩ else ⟨243,39,9,257,42,10⟩) else (bif Nat.ble i 406 then ⟨258,36,9,273,39,10⟩ else ⟨147,27,1,162,32,2⟩))) else (bif Nat.ble i 411 then (bif Nat.ble i 409 then (bif Nat.ble i 408 then ⟨320,29,5,332,33,7⟩ else ⟨258,23,1,289,28,5⟩) else (bif Nat.ble i 410 then ⟨195,21,1,210,26,4⟩ else ⟨168,61,5,184,63,6⟩)) else (bif Nat.ble i 413 then (bif Nat.ble i 412 then ⟨168,50,5,182,53,6⟩ else ⟨179,45,7,194,49,8⟩) else (bif Nat.ble i 414 then ⟨188,50,9,203,53,10⟩ else ⟨34,73,5,59,78,6⟩)))))

def boxes13 (i : Nat) : Bounds :=
  (bif Nat.ble i 431 then (bif Nat.ble i 423 then (bif Nat.ble i 419 then (bif Nat.ble i 417 then (bif Nat.ble i 416 then ⟨101,33,3,115,38,4⟩ else ⟨179,45,9,194,49,10⟩) else (bif Nat.ble i 418 then ⟨273,42,1,286,47,2⟩ else ⟨163,45,3,178,49,4⟩)) else (bif Nat.ble i 421 then (bif Nat.ble i 420 then ⟨79,56,1,93,61,3⟩ else ⟨163,39,5,178,44,6⟩) else (bif Nat.ble i 422 then ⟨116,27,5,130,32,6⟩ else ⟨272,48,1,285,50,2⟩))) else (bif Nat.ble i 427 then (bif Nat.ble i 425 then (bif Nat.ble i 424 then ⟨90,65,12,101,67,13⟩ else ⟨50,56,7,64,61,9⟩) else (bif Nat.ble i 426 then ⟨65,50,10,78,55,11⟩ else ⟨274,30,10,288,34,10⟩)) else (bif Nat.ble i 429 then (bif Nat.ble i 428 then ⟨211,21,1,226,26,4⟩ else ⟨154,64,5,169,67,6⟩) else (bif Nat.ble i 430 then ⟨168,57,5,182,60,6⟩ else ⟨94,68,4,108,72,6⟩)))) else (bif Nat.ble i 439 then (bif Nat.ble i 435 then (bif Nat.ble i 433 then (bif Nat.ble i 432 then ⟨92,24,1,99,26,2⟩ else ⟨42,27,1,56,29,2⟩) else (bif Nat.ble i 434 then ⟨195,45,9,210,49,10⟩ else ⟨163,39,3,178,44,4⟩)) else (bif Nat.ble i 437 then (bif Nat.ble i 436 then ⟨45,45,3,70,49,4⟩ else ⟨195,39,9,210,44,11⟩) else (bif Nat.ble i 438 then ⟨123,50,12,137,54,13⟩ else ⟨101,39,5,115,44,6⟩))) else (bif Nat.ble i 443 then (bif Nat.ble i 441 then (bif Nat.ble i 440 then ⟨131,45,11,146,49,12⟩ else ⟨131,15,1,146,20,2⟩) else (bif Nat.ble i 442 then ⟨147,45,13,162,49,14⟩ else ⟨93,50,12,107,54,13⟩)) else (bif Nat.ble i 445 then (bif Nat.ble i 444 then ⟨93,50,16,107,54,18⟩ else ⟨178,45,13,192,47,14⟩) else (bif Nat.ble i 446 then ⟨70,45,11,85,49,12⟩ else ⟨289,29,7,304,32,10⟩)))))

def boxes14 (i : Nat) : Bounds :=
  (bif Nat.ble i 463 then (bif Nat.ble i 455 then (bif Nat.ble i 451 then (bif Nat.ble i 449 then (bif Nat.ble i 448 then ⟨34,79,9,46,83,11⟩ else ⟨109,68,4,123,72,6⟩) else (bif Nat.ble i 450 then ⟨112,73,3,137,78,4⟩ else ⟨124,62,7,137,64,9⟩)) else (bif Nat.ble i 453 then (bif Nat.ble i 452 then ⟨258,42,3,272,47,4⟩ else ⟨138,68,5,149,70,6⟩) else (bif Nat.ble i 454 then ⟨45,39,3,70,41,4⟩ else ⟨60,73,7,85,78,8⟩))) else (bif Nat.ble i 459 then (bif Nat.ble i 457 then (bif Nat.ble i 456 then ⟨94,50,1,108,55,3⟩ else ⟨163,27,3,178,32,4⟩) else (bif Nat.ble i 458 then ⟨211,39,9,226,44,11⟩ else ⟨79,50,7,93,55,9⟩)) else (bif Nat.ble i 461 then (bif Nat.ble i 460 then ⟨53,62,10,78,67,11⟩ else ⟨71,27,2,78,28,2⟩) else (bif Nat.ble i 462 then ⟨179,33,5,194,38,6⟩ else ⟨116,33,7,130,38,8⟩)))) else (bif Nat.ble i 471 then (bif Nat.ble i 467 then (bif Nat.ble i 465 then (bif Nat.ble i 464 then ⟨195,33,5,210,38,6⟩ else ⟨289,33,7,306,36,8⟩) else (bif Nat.ble i 466 then ⟨38,50,1,50,55,3⟩ else ⟨48,56,15,62,61,16⟩)) else (bif Nat.ble i 469 then (bif Nat.ble i 468 then ⟨211,27,1,226,32,2⟩ else ⟨44,39,7,70,44,8⟩) else (bif Nat.ble i 470 then ⟨109,62,4,123,67,6⟩ else ⟨153,57,7,167,60,8⟩))) else (bif Nat.ble i 475 then (bif Nat.ble i 473 then (bif Nat.ble i 472 then ⟨153,61,5,167,63,6⟩ else ⟨86,33,7,100,38,8⟩) else (bif Nat.ble i 474 then ⟨228,54,1,255,56,2⟩ else ⟨116,45,3,130,49,4⟩)) else (bif Nat.ble i 477 then (bif Nat.ble i 476 then ⟨44,91,1,56,95,3⟩ else ⟨211,45,9,226,48,10⟩) else (bif Nat.ble i 478 then ⟨79,56,7,93,61,9⟩ else ⟨53,65,7,78,67,9⟩)))))

def boxes15 (i : Nat) : Bounds :=
  (bif Nat.ble i 495 then (bif Nat.ble i 487 then (bif Nat.ble i 483 then (bif Nat.ble i 481 then (bif Nat.ble i 480 then ⟨131,33,7,146,38,8⟩ else ⟨51,68,12,77,72,13⟩) else (bif Nat.ble i 482 then ⟨65,56,7,78,61,9⟩ else ⟨108,50,16,137,53,17⟩)) else (bif Nat.ble i 485 then (bif Nat.ble i 484 then ⟨101,39,9,115,44,10⟩ else ⟨131,39,11,146,44,12⟩) else (bif Nat.ble i 486 then ⟨258,30,10,273,35,11⟩ else ⟨147,33,11,162,38,12⟩))) else (bif Nat.ble i 491 then (bif Nat.ble i 489 then (bif Nat.ble i 488 then ⟨290,24,6,321,28,9⟩ else ⟨39,85,5,51,89,7⟩) else (bif Nat.ble i 490 then ⟨57,30,3,63,32,4⟩ else ⟨211,45,5,226,49,6⟩)) else (bif Nat.ble i 493 then (bif Nat.ble i 492 then ⟨138,64,3,154,67,4⟩ else ⟨154,57,9,168,59,10⟩) else (bif Nat.ble i 494 then ⟨227,39,7,242,44,8⟩ else ⟨94,56,10,108,61,11⟩)))) else (bif Nat.ble i 503 then (bif Nat.ble i 499 then (bif Nat.ble i 497 then (bif Nat.ble i 496 then ⟨57,33,3,63,35,4⟩ else ⟨195,39,7,210,44,8⟩) else (bif Nat.ble i 498 then ⟨66,68,7,78,72,9⟩ else ⟨147,45,11,162,49,12⟩)) else (bif Nat.ble i 501 then (bif Nat.ble i 500 then ⟨131,45,7,146,49,8⟩ else ⟨320,36,1,345,38,3⟩) else (bif Nat.ble i 502 then ⟨53,62,7,78,64,9⟩ else ⟨147,45,15,162,49,16⟩))) else (bif Nat.ble i 507 then (bif Nat.ble i 505 then (bif Nat.ble i 504 then ⟨147,39,11,162,44,12⟩ else ⟨195,33,7,210,38,8⟩) else (bif Nat.ble i 506 then ⟨19,57,19,33,61,20⟩ else ⟨63,57,17,77,61,19⟩)) else (bif Nat.ble i 509 then (bif Nat.ble i 508 then ⟨62,79,1,85,84,2⟩ else ⟨116,33,5,130,38,6⟩) else (bif Nat.ble i 510 then ⟨86,27,1,93,29,2⟩ else ⟨86,30,3,100,32,4⟩)))))

def boxes16 (i : Nat) : Bounds :=
  (bif Nat.ble i 527 then (bif Nat.ble i 519 then (bif Nat.ble i 515 then (bif Nat.ble i 513 then (bif Nat.ble i 512 then ⟨79,27,3,85,29,4⟩ else ⟨227,45,7,242,48,8⟩) else (bif Nat.ble i 514 then ⟨138,54,9,154,56,12⟩ else ⟨131,45,5,146,49,6⟩)) else (bif Nat.ble i 517 then (bif Nat.ble i 516 then ⟨163,45,7,178,49,8⟩ else ⟨16,39,7,29,44,8⟩) else (bif Nat.ble i 518 then ⟨64,33,3,70,35,4⟩ else ⟨94,50,7,108,55,9⟩))) else (bif Nat.ble i 523 then (bif Nat.ble i 521 then (bif Nat.ble i 520 then ⟨27,59,4,50,61,6⟩ else ⟨243,33,7,257,38,8⟩) else (bif Nat.ble i 522 then ⟨78,60,12,90,64,14⟩ else ⟨108,55,14,122,59,15⟩)) else (bif Nat.ble i 525 then (bif Nat.ble i 524 then ⟨147,39,13,162,44,14⟩ else ⟨116,45,11,130,49,12⟩) else (bif Nat.ble i 526 then ⟨131,39,13,146,44,14⟩ else ⟨22,45,1,44,49,2⟩)))) else (bif Nat.ble i 535 then (bif Nat.ble i 531 then (bif Nat.ble i 529 then (bif Nat.ble i 528 then ⟨86,45,15,100,49,16⟩ else ⟨289,29,4,304,32,6⟩) else (bif Nat.ble i 530 then ⟨55,68,1,66,72,3⟩ else ⟨198,50,7,218,53,8⟩)) else (bif Nat.ble i 533 then (bif Nat.ble i 532 then ⟨153,61,7,166,63,8⟩ else ⟨227,45,5,242,49,6⟩) else (bif Nat.ble i 534 then ⟨101,33,5,115,38,6⟩ else ⟨179,45,5,194,49,6⟩))) else (bif Nat.ble i 539 then (bif Nat.ble i 537 then (bif Nat.ble i 536 then ⟨168,61,1,182,63,2⟩ else ⟨163,45,5,178,49,6⟩) else (bif Nat.ble i 538 then ⟨124,50,10,137,55,11⟩ else ⟨86,27,3,93,29,4⟩)) else (bif Nat.ble i 541 then (bif Nat.ble i 540 then ⟨71,29,1,78,29,2⟩ else ⟨258,48,3,267,49,4⟩) else (bif Nat.ble i 542 then ⟨163,45,11,178,49,12⟩ else ⟨26,62,10,52,67,11⟩)))))

def boxes17 (i : Nat) : Bounds :=
  (bif Nat.ble i 559 then (bif Nat.ble i 551 then (bif Nat.ble i 547 then (bif Nat.ble i 545 then (bif Nat.ble i 544 then ⟨84,26,1,91,26,2⟩ else ⟨227,33,7,242,38,8⟩) else (bif Nat.ble i 546 then ⟨24,50,1,37,55,3⟩ else ⟨211,33,11,226,38,12⟩)) else (bif Nat.ble i 549 then (bif Nat.ble i 548 then ⟨116,21,1,130,23,2⟩ else ⟨163,33,11,178,38,12⟩) else (bif Nat.ble i 550 then ⟨34,56,15,47,61,16⟩ else ⟨351,29,3,362,31,4⟩))) else (bif Nat.ble i 555 then (bif Nat.ble i 553 then (bif Nat.ble i 552 then ⟨289,29,1,319,32,3⟩ else ⟨71,33,3,85,35,4⟩) else (bif Nat.ble i 554 then ⟨109,62,10,134,64,11⟩ else ⟨71,33,1,85,35,2⟩)) else (bif Nat.ble i 557 then (bif Nat.ble i 556 then ⟨50,30,1,56,31,2⟩ else ⟨86,73,7,105,76,8⟩) else (bif Nat.ble i 558 then ⟨71,33,7,85,38,8⟩ else ⟨147,39,5,162,44,6⟩)))) else (bif Nat.ble i 567 then (bif Nat.ble i 563 then (bif Nat.ble i 561 then (bif Nat.ble i 560 then ⟨172,68,1,185,70,2⟩ else ⟨86,79,1,108,84,2⟩) else (bif Nat.ble i 562 then ⟨23,56,10,49,61,11⟩ else ⟨101,27,5,115,32,6⟩)) else (bif Nat.ble i 565 then (bif Nat.ble i 564 then ⟨116,45,9,130,49,10⟩ else ⟨227,33,9,242,38,10⟩) else (bif Nat.ble i 566 then ⟨36,50,7,49,55,9⟩ else ⟨211,33,9,226,38,10⟩))) else (bif Nat.ble i 571 then (bif Nat.ble i 569 then (bif Nat.ble i 568 then ⟨179,33,9,194,38,10⟩ else ⟨163,27,5,178,32,6⟩) else (bif Nat.ble i 570 then ⟨227,33,1,242,38,2⟩ else ⟨163,21,1,178,26,2⟩)) else (bif Nat.ble i 573 then (bif Nat.ble i 572 then ⟨36,73,1,60,78,2⟩ else ⟨124,68,4,137,72,6⟩) else (bif Nat.ble i 574 then ⟨198,61,1,219,63,3⟩ else ⟨124,62,4,137,64,6⟩)))))

def boxes18 (i : Nat) : Bounds :=
  (bif Nat.ble i 591 then (bif Nat.ble i 583 then (bif Nat.ble i 579 then (bif Nat.ble i 577 then (bif Nat.ble i 576 then ⟨86,45,3,100,49,4⟩ else ⟨124,56,7,137,58,9⟩) else (bif Nat.ble i 578 then ⟨109,79,1,130,83,3⟩ else ⟨100,21,5,115,26,6⟩)) else (bif Nat.ble i 581 then (bif Nat.ble i 580 then ⟨27,27,1,41,32,2⟩ else ⟨163,33,5,178,38,6⟩) else (bif Nat.ble i 582 then ⟨109,50,10,123,55,11⟩ else ⟨57,33,1,63,35,2⟩))) else (bif Nat.ble i 587 then (bif Nat.ble i 585 then (bif Nat.ble i 584 then ⟨21,45,3,44,49,4⟩ else ⟨195,39,12,210,44,14⟩) else (bif Nat.ble i 586 then ⟨289,33,4,319,35,6⟩ else ⟨65,50,7,78,55,9⟩)) else (bif Nat.ble i 589 then (bif Nat.ble i 588 then ⟨163,33,7,178,38,8⟩ else ⟨78,50,12,92,54,13⟩) else (bif Nat.ble i 590 then ⟨116,39,11,130,44,12⟩ else ⟨147,27,9,162,32,10⟩)))) else (bif Nat.ble i 599 then (bif Nat.ble i 595 then (bif Nat.ble i 593 then (bif Nat.ble i 592 then ⟨351,29,1,365,34,2⟩ else ⟨258,33,1,288,35,3⟩) else (bif Nat.ble i 594 then ⟨258,29,7,273,32,9⟩ else ⟨109,68,7,120,72,9⟩)) else (bif Nat.ble i 597 then (bif Nat.ble i 596 then ⟨71,30,1,78,32,2⟩ else ⟨92,21,1,99,23,2⟩) else (bif Nat.ble i 598 then ⟨124,65,4,137,67,6⟩ else ⟨86,30,1,100,32,2⟩))) else (bif Nat.ble i 603 then (bif Nat.ble i 601 then (bif Nat.ble i 600 then ⟨168,50,7,182,53,8⟩ else ⟨116,39,3,130,41,4⟩) else (bif Nat.ble i 602 then ⟨273,42,3,286,46,4⟩ else ⟨189,64,1,205,67,2⟩)) else (bif Nat.ble i 605 then (bif Nat.ble i 604 then ⟨86,33,9,100,38,10⟩ else ⟨64,29,1,70,29,2⟩) else (bif Nat.ble i 606 then ⟨52,85,5,64,87,6⟩ else ⟨100,15,1,115,20,2⟩)))))

def boxes19 (i : Nat) : Bounds :=
  (bif Nat.ble i 623 then (bif Nat.ble i 615 then (bif Nat.ble i 611 then (bif Nat.ble i 609 then (bif Nat.ble i 608 then ⟨24,62,12,37,67,14⟩ else ⟨131,45,9,146,49,10⟩) else (bif Nat.ble i 610 then ⟨163,39,11,178,44,12⟩ else ⟨116,45,15,130,49,16⟩)) else (bif Nat.ble i 613 then (bif Nat.ble i 612 then ⟨227,33,3,242,38,4⟩ else ⟨24,67,17,46,70,19⟩) else (bif Nat.ble i 614 then ⟨20,56,15,33,61,16⟩ else ⟨63,50,15,77,55,16⟩))) else (bif Nat.ble i 619 then (bif Nat.ble i 617 then (bif Nat.ble i 616 then ⟨227,27,3,242,32,4⟩ else ⟨64,30,1,70,32,2⟩) else (bif Nat.ble i 618 then ⟨124,65,7,137,67,9⟩ else ⟨138,61,1,152,63,4⟩)) else (bif Nat.ble i 621 then (bif Nat.ble i 620 then ⟨195,45,5,210,49,6⟩ else ⟨168,54,7,182,56,8⟩) else (bif Nat.ble i 622 then ⟨28,33,5,40,38,6⟩ else ⟨101,33,7,115,38,8⟩)))) else (bif Nat.ble i 631 then (bif Nat.ble i 627 then (bif Nat.ble i 625 then (bif Nat.ble i 624 then ⟨71,33,5,85,38,6⟩ else ⟨168,59,7,176,60,7⟩) else (bif Nat.ble i 626 then ⟨71,39,3,85,44,4⟩ else ⟨86,33,3,100,35,4⟩)) else (bif Nat.ble i 629 then (bif Nat.ble i 628 then ⟨54,62,4,78,64,6⟩ else ⟨287,42,3,297,44,4⟩) else (bif Nat.ble i 630 then ⟨24,56,7,49,58,9⟩ else ⟨116,27,9,130,32,10⟩))) else (bif Nat.ble i 635 then (bif Nat.ble i 633 then (bif Nat.ble i 632 then ⟨183,57,7,186,57,7⟩ else ⟨123,55,14,133,57,15⟩) else (bif Nat.ble i 634 then ⟨179,33,7,194,38,8⟩ else ⟨147,33,9,162,38,10⟩)) else (bif Nat.ble i 637 then (bif Nat.ble i 636 then ⟨195,27,1,210,32,2⟩ else ⟨26,8,1,35,9,2⟩) else (bif Nat.ble i 638 then ⟨56,36,5,70,38,6⟩ else ⟨448,3,1,510,15,3⟩)))))

def boxes20 (i : Nat) : Bounds :=
  (bif Nat.ble i 655 then (bif Nat.ble i 647 then (bif Nat.ble i 643 then (bif Nat.ble i 641 then (bif Nat.ble i 640 then ⟨53,15,3,67,17,4⟩ else ⟨53,20,1,60,20,2⟩) else (bif Nat.ble i 642 then ⟨227,15,5,257,20,6⟩ else ⟨84,21,5,99,23,6⟩)) else (bif Nat.ble i 645 then (bif Nat.ble i 644 then ⟨33,50,12,47,55,14⟩ else ⟨36,4,1,39,4,1⟩) else (bif Nat.ble i 646 then ⟨5,11,2,8,11,2⟩ else ⟨56,27,7,70,29,8⟩))) else (bif Nat.ble i 651 then (bif Nat.ble i 649 then (bif Nat.ble i 648 then ⟨57,29,3,63,29,4⟩ else ⟨23,24,3,36,26,4⟩) else (bif Nat.ble i 650 then ⟨45,24,1,52,26,2⟩ else ⟨84,15,1,99,17,2⟩)) else (bif Nat.ble i 653 then (bif Nat.ble i 652 then ⟨36,12,3,51,14,4⟩ else ⟨4,11,3,7,11,3⟩) else (bif Nat.ble i 654 then ⟨13,33,7,26,35,8⟩ else ⟨42,29,3,49,29,4⟩)))) else (bif Nat.ble i 663 then (bif Nat.ble i 659 then (bif Nat.ble i 657 then (bif Nat.ble i 656 then ⟨22,15,3,36,17,4⟩ else ⟨61,18,1,67,20,2⟩) else (bif Nat.ble i 658 then ⟨86,30,5,100,32,6⟩ else ⟨84,21,7,99,23,7⟩)) else (bif Nat.ble i 661 then (bif Nat.ble i 660 then ⟨68,3,1,99,8,2⟩ else ⟨68,9,3,83,11,3⟩) else (bif Nat.ble i 662 then ⟨30,6,2,35,6,2⟩ else ⟨9,10,1,12,11,1⟩))) else (bif Nat.ble i 667 then (bif Nat.ble i 665 then (bif Nat.ble i 664 then ⟨10,27,7,25,29,8⟩ else ⟨42,32,3,49,32,4⟩) else (bif Nat.ble i 666 then ⟨37,18,5,52,20,6⟩ else ⟨53,24,5,60,26,6⟩)) else (bif Nat.ble i 669 then (bif Nat.ble i 668 then ⟨71,29,3,78,29,4⟩ else ⟨84,15,3,99,17,4⟩) else (bif Nat.ble i 670 then ⟨84,9,3,99,14,4⟩ else ⟨17,50,15,47,55,16⟩)))))

def boxes21 (i : Nat) : Bounds :=
  (bif Nat.ble i 687 then (bif Nat.ble i 679 then (bif Nat.ble i 675 then (bif Nat.ble i 673 then (bif Nat.ble i 672 then ⟨55,27,9,69,32,10⟩ else ⟨41,36,5,55,38,6⟩) else (bif Nat.ble i 674 then ⟨45,18,3,52,20,4⟩ else ⟨68,24,7,83,26,8⟩)) else (bif Nat.ble i 677 then (bif Nat.ble i 676 then ⟨92,24,3,99,26,4⟩ else ⟨131,15,3,146,20,4⟩) else (bif Nat.ble i 678 then ⟨48,50,12,62,55,14⟩ else ⟨11,33,9,39,38,12⟩))) else (bif Nat.ble i 683 then (bif Nat.ble i 681 then (bif Nat.ble i 680 then ⟨15,36,5,27,38,6⟩ else ⟨7,21,7,21,26,8⟩) else (bif Nat.ble i 682 then ⟨53,26,3,60,26,4⟩ else ⟨116,21,7,130,26,8⟩)) else (bif Nat.ble i 685 then (bif Nat.ble i 684 then ⟨68,15,1,75,17,2⟩ else ⟨163,21,3,178,26,4⟩) else (bif Nat.ble i 686 then ⟨42,39,11,55,44,12⟩ else ⟨40,3,1,43,4,1⟩)))) else (bif Nat.ble i 695 then (bif Nat.ble i 691 then (bif Nat.ble i 689 then (bif Nat.ble i 688 then ⟨9,10,2,12,11,2⟩ else ⟨12,30,5,25,32,6⟩) else (bif Nat.ble i 690 then ⟨42,30,3,49,31,4⟩ else ⟨37,15,5,52,17,5⟩)) else (bif Nat.ble i 693 then (bif Nat.ble i 692 then ⟨22,18,1,36,20,2⟩ else ⟨71,27,1,78,28,1⟩) else (bif Nat.ble i 694 then ⟨68,18,3,83,20,4⟩ else ⟨68,9,1,83,14,2⟩))) else (bif Nat.ble i 699 then (bif Nat.ble i 697 then (bif Nat.ble i 696 then ⟨258,24,6,289,28,9⟩ else ⟨48,57,17,62,61,18⟩) else (bif Nat.ble i 698 then ⟨56,33,5,70,35,6⟩ else ⟨37,24,5,52,26,6⟩)) else (bif Nat.ble i 701 then (bif Nat.ble i 700 then ⟨53,18,1,60,19,2⟩ else ⟨227,21,1,257,26,4⟩) else (bif Nat.ble i 702 then ⟨68,24,5,83,26,6⟩ else ⟨42,45,15,69,49,16⟩)))))

def boxes22 (i : Nat) : Bounds :=
  (bif Nat.ble i 719 then (bif Nat.ble i 711 then (bif Nat.ble i 707 then (bif Nat.ble i 705 then (bif Nat.ble i 704 then ⟨48,51,17,62,56,18⟩ else ⟨41,30,5,55,32,6⟩) else (bif Nat.ble i 706 then ⟨333,29,5,344,31,6⟩ else ⟨37,21,5,52,23,6⟩)) else (bif Nat.ble i 709 then (bif Nat.ble i 708 then ⟨37,23,1,44,23,2⟩ else ⟨227,15,1,257,20,4⟩) else (bif Nat.ble i 710 then ⟨68,21,5,83,23,6⟩ else ⟨179,21,1,194,26,4⟩))) else (bif Nat.ble i 715 then (bif Nat.ble i 713 then (bif Nat.ble i 712 then ⟨42,45,13,69,49,14⟩ else ⟨131,21,5,146,26,8⟩) else (bif Nat.ble i 714 then ⟨12,10,3,19,11,3⟩ else ⟨56,33,7,70,38,8⟩)) else (bif Nat.ble i 717 then (bif Nat.ble i 716 then ⟨64,27,5,70,29,6⟩ else ⟨21,18,5,36,20,6⟩) else (bif Nat.ble i 718 then ⟨147,27,7,162,32,8⟩ else ⟨61,24,3,67,25,3⟩)))) else (bif Nat.ble i 727 then (bif Nat.ble i 723 then (bif Nat.ble i 721 then (bif Nat.ble i 720 then ⟨84,18,5,99,20,6⟩ else ⟨76,21,3,83,22,4⟩) else (bif Nat.ble i 722 then ⟨20,13,3,35,14,4⟩ else ⟨16,9,2,20,9,2⟩)) else (bif Nat.ble i 725 then (bif Nat.ble i 724 then ⟨41,30,7,55,32,8⟩ else ⟨50,32,1,56,32,2⟩) else (bif Nat.ble i 726 then ⟨37,24,7,52,26,8⟩ else ⟨86,27,7,100,32,8⟩))) else (bif Nat.ble i 731 then (bif Nat.ble i 729 then (bif Nat.ble i 728 then ⟨100,18,5,115,20,6⟩ else ⟨322,3,1,384,15,5⟩) else (bif Nat.ble i 730 then ⟨17,39,5,30,41,6⟩ else ⟨179,21,7,194,26,8⟩)) else (bif Nat.ble i 733 then (bif Nat.ble i 732 then ⟨13,12,1,19,12,2⟩ else ⟨27,33,7,40,38,8⟩) else (bif Nat.ble i 734 then ⟨56,27,5,63,29,6⟩ else ⟨84,15,5,99,17,5⟩)))))

def boxes23 (i : Nat) : Bounds :=
  (bif Nat.ble i 751 then (bif Nat.ble i 743 then (bif Nat.ble i 739 then (bif Nat.ble i 737 then (bif Nat.ble i 736 then ⟨76,26,3,83,26,4⟩ else ⟨30,39,7,43,44,8⟩) else (bif Nat.ble i 738 then ⟨26,7,1,35,7,1⟩ else ⟨35,50,10,49,55,11⟩)) else (bif Nat.ble i 741 then (bif Nat.ble i 740 then ⟨14,33,5,27,35,6⟩ else ⟨53,24,3,60,25,4⟩) else (bif Nat.ble i 742 then ⟨116,21,5,130,26,6⟩ else ⟨100,21,3,115,23,4⟩))) else (bif Nat.ble i 747 then (bif Nat.ble i 745 then (bif Nat.ble i 744 then ⟨211,27,7,226,32,8⟩ else ⟨147,21,3,162,26,4⟩) else (bif Nat.ble i 746 then ⟨42,39,9,55,44,10⟩ else ⟨131,15,5,162,20,6⟩)) else (bif Nat.ble i 749 then (bif Nat.ble i 748 then ⟨5,11,1,8,11,1⟩ else ⟨11,27,5,25,29,6⟩) else (bif Nat.ble i 750 then ⟨50,29,3,56,29,4⟩ else ⟨53,24,7,67,26,8⟩)))) else (bif Nat.ble i 759 then (bif Nat.ble i 755 then (bif Nat.ble i 753 then (bif Nat.ble i 752 then ⟨22,15,1,36,17,2⟩ else ⟨195,3,1,257,14,4⟩) else (bif Nat.ble i 754 then ⟨68,15,3,83,17,4⟩ else ⟨258,18,6,289,23,7⟩)) else (bif Nat.ble i 757 then (bif Nat.ble i 756 then ⟨131,9,1,162,14,4⟩ else ⟨5,12,1,12,12,2⟩) else (bif Nat.ble i 758 then ⟨25,27,9,39,32,10⟩ else ⟨29,36,3,41,38,4⟩))) else (bif Nat.ble i 763 then (bif Nat.ble i 761 then (bif Nat.ble i 760 then ⟨37,24,3,52,26,4⟩ else ⟨61,26,3,67,26,4⟩) else (bif Nat.ble i 762 then ⟨100,21,7,115,26,8⟩ else ⟨68,21,3,75,23,4⟩)) else (bif Nat.ble i 765 then (bif Nat.ble i 764 then ⟨195,27,7,210,32,8⟩ else ⟨147,15,3,162,20,4⟩) else (bif Nat.ble i 766 then ⟨14,39,9,41,44,12⟩ else ⟨52,9,3,67,11,3⟩)))))

def boxes24 (i : Nat) : Bounds :=
  (bif Nat.ble i 783 then (bif Nat.ble i 775 then (bif Nat.ble i 771 then (bif Nat.ble i 769 then (bif Nat.ble i 768 then ⟨16,9,1,20,9,1⟩ else ⟨14,36,7,26,38,8⟩) else (bif Nat.ble i 770 then ⟨15,33,3,21,34,4⟩ else ⟨53,15,1,60,17,2⟩)) else (bif Nat.ble i 773 then (bif Nat.ble i 772 then ⟨71,27,5,85,29,6⟩ else ⟨84,24,7,99,26,8⟩) else (bif Nat.ble i 774 then ⟨100,3,1,130,8,2⟩ else ⟨68,12,3,83,14,4⟩))) else (bif Nat.ble i 779 then (bif Nat.ble i 777 then (bif Nat.ble i 776 then ⟨163,3,1,194,14,4⟩ else ⟨20,13,1,35,14,2⟩) else (bif Nat.ble i 778 then ⟨55,33,9,69,38,12⟩ else ⟨35,30,3,41,32,4⟩)) else (bif Nat.ble i 781 then (bif Nat.ble i 780 then ⟨10,21,1,23,26,2⟩ else ⟨37,21,1,44,22,2⟩) else (bif Nat.ble i 782 then ⟨195,21,5,226,26,8⟩ else ⟨71,42,7,85,44,8⟩)))) else (bif Nat.ble i 791 then (bif Nat.ble i 787 then (bif Nat.ble i 785 then (bif Nat.ble i 784 then ⟨17,45,11,41,49,12⟩ else ⟨26,9,3,35,9,3⟩) else (bif Nat.ble i 786 then ⟨17,51,17,47,56,18⟩ else ⟨26,27,5,40,29,6⟩)) else (bif Nat.ble i 789 then (bif Nat.ble i 788 then ⟨57,27,3,63,28,3⟩ else ⟨53,18,3,67,20,4⟩) else (bif Nat.ble i 790 then ⟨53,21,1,60,23,2⟩ else ⟨227,21,5,257,26,8⟩))) else (bif Nat.ble i 795 then (bif Nat.ble i 793 then (bif Nat.ble i 792 then ⟨84,24,5,99,26,6⟩ else ⟨48,50,15,62,55,16⟩) else (bif Nat.ble i 794 then ⟨21,9,3,25,9,3⟩ else ⟨9,27,9,24,32,10⟩)) else (bif Nat.ble i 797 then (bif Nat.ble i 796 then ⟨29,33,3,41,35,4⟩ else ⟨37,21,3,52,23,4⟩) else (bif Nat.ble i 798 then ⟨45,20,1,52,20,2⟩ else ⟨116,15,5,130,20,6⟩)))))

def boxes25 (i : Nat) : Bounds :=
  (bif Nat.ble i 815 then (bif Nat.ble i 807 then (bif Nat.ble i 803 then (bif Nat.ble i 801 then (bif Nat.ble i 800 then ⟨92,21,3,99,23,4⟩ else ⟨195,27,5,210,32,6⟩) else (bif Nat.ble i 802 then ⟨147,15,1,162,20,2⟩ else ⟨131,3,1,162,8,2⟩)) else (bif Nat.ble i 805 then (bif Nat.ble i 804 then ⟨163,15,5,194,20,6⟩ else ⟨8,10,1,8,10,1⟩) else (bif Nat.ble i 806 then ⟨56,30,7,70,32,8⟩ else ⟨50,27,3,56,28,4⟩))) else (bif Nat.ble i 811 then (bif Nat.ble i 809 then (bif Nat.ble i 808 then ⟨53,21,7,67,23,7⟩ else ⟨354,16,5,384,27,7⟩) else (bif Nat.ble i 810 then ⟨84,18,1,99,20,2⟩ else ⟨116,9,1,130,14,4⟩)) else (bif Nat.ble i 813 then (bif Nat.ble i 812 then ⟨163,15,1,194,20,4⟩ else ⟨15,45,13,41,49,16⟩) else (bif Nat.ble i 814 then ⟨52,3,1,67,8,2⟩ else ⟨36,5,1,43,5,1⟩)))) else (bif Nat.ble i 823 then (bif Nat.ble i 819 then (bif Nat.ble i 817 then (bif Nat.ble i 816 then ⟨30,6,1,35,6,1⟩ else ⟨14,30,1,26,32,2⟩) else (bif Nat.ble i 818 then ⟨42,33,3,49,35,4⟩ else ⟨10,24,3,22,26,4⟩)) else (bif Nat.ble i 821 then (bif Nat.ble i 820 then ⟨53,21,3,67,23,4⟩ else ⟨68,24,4,75,25,4⟩) else (bif Nat.ble i 822 then ⟨70,27,9,85,32,10⟩ else ⟨18,39,3,31,41,4⟩))) else (bif Nat.ble i 827 then (bif Nat.ble i 825 then (bif Nat.ble i 824 then ⟨44,3,1,51,5,1⟩ else ⟨33,5,1,35,5,1⟩) else (bif Nat.ble i 826 then ⟨26,27,7,40,32,8⟩ else ⟨50,33,3,56,35,4⟩)) else (bif Nat.ble i 829 then (bif Nat.ble i 828 then ⟨5,15,5,20,17,5⟩ else ⟨6,15,1,21,20,4⟩) else (bif Nat.ble i 830 then ⟨258,16,1,289,22,5⟩ else ⟨76,24,1,83,25,1⟩)))))

def boxes26 (i : Nat) : Bounds :=
  (bif Nat.ble i 847 then (bif Nat.ble i 839 then (bif Nat.ble i 835 then (bif Nat.ble i 833 then (bif Nat.ble i 832 then ⟨86,27,9,100,32,10⟩ else ⟨19,42,3,31,44,4⟩) else (bif Nat.ble i 834 then ⟨52,12,3,67,14,4⟩ else ⟨41,27,7,55,29,8⟩)) else (bif Nat.ble i 837 then (bif Nat.ble i 836 then ⟨16,35,3,21,35,4⟩ else ⟨37,21,7,52,23,7⟩) else (bif Nat.ble i 838 then ⟨71,30,5,85,32,6⟩ else ⟨100,15,5,115,17,5⟩))) else (bif Nat.ble i 843 then (bif Nat.ble i 841 then (bif Nat.ble i 840 then ⟨385,3,1,447,15,5⟩ else ⟨86,33,11,100,38,12⟩) else (bif Nat.ble i 842 then ⟨258,3,1,321,15,5⟩ else ⟨36,6,1,51,8,2⟩)) else (bif Nat.ble i 845 then (bif Nat.ble i 844 then ⟨4,12,3,11,12,4⟩ else ⟨41,33,7,55,38,8⟩) else (bif Nat.ble i 846 then ⟨41,27,5,48,29,6⟩ else ⟨6,18,5,20,20,6⟩)))) else (bif Nat.ble i 855 then (bif Nat.ble i 851 then (bif Nat.ble i 849 then (bif Nat.ble i 848 then ⟨70,39,13,85,44,14⟩ else ⟨290,16,1,321,22,5⟩) else (bif Nat.ble i 850 then ⟨68,15,5,83,17,5⟩ else ⟨68,26,3,75,26,4⟩)) else (bif Nat.ble i 853 then (bif Nat.ble i 852 then ⟨31,39,5,43,44,6⟩ else ⟨39,3,1,39,3,1⟩) else (bif Nat.ble i 854 then ⟨8,10,2,8,10,2⟩ else ⟨27,27,3,41,29,4⟩))) else (bif Nat.ble i 859 then (bif Nat.ble i 857 then (bif Nat.ble i 856 then ⟨64,29,3,70,29,4⟩ else ⟨23,21,3,36,23,4⟩) else (bif Nat.ble i 858 then ⟨37,24,1,44,26,2⟩ else ⟨179,27,9,194,32,10⟩)) else (bif Nat.ble i 861 then (bif Nat.ble i 860 then ⟨100,18,3,115,20,4⟩ else ⟨13,39,13,41,44,14⟩) else (bif Nat.ble i 862 then ⟨36,9,3,51,11,3⟩ else ⟨8,10,3,11,11,3⟩)))))

def boxes27 (i : Nat) : Bounds :=
  (bif Nat.ble i 879 then (bif Nat.ble i 871 then (bif Nat.ble i 867 then (bif Nat.ble i 865 then (bif Nat.ble i 864 then ⟨11,30,7,25,32,8⟩ else ⟨42,27,3,49,28,4⟩) else (bif Nat.ble i 866 then ⟨61,24,5,67,26,6⟩ else ⟨86,27,5,100,29,6⟩)) else (bif Nat.ble i 869 then (bif Nat.ble i 868 then ⟨84,18,3,99,20,4⟩ else ⟨84,9,1,99,14,2⟩) else (bif Nat.ble i 870 then ⟨290,18,6,321,23,7⟩ else ⟨40,33,9,54,38,12⟩))) else (bif Nat.ble i 875 then (bif Nat.ble i 873 then (bif Nat.ble i 872 then ⟨27,30,3,34,32,4⟩ else ⟨22,21,5,36,26,8⟩) else (bif Nat.ble i 874 then ⟨53,21,5,67,23,6⟩ else ⟨195,15,5,226,20,6⟩)) else (bif Nat.ble i 877 then (bif Nat.ble i 876 then ⟨76,15,1,83,17,2⟩ else ⟨56,39,11,69,44,12⟩) else (bif Nat.ble i 878 then ⟨6,13,1,19,14,2⟩ else ⟨385,23,1,410,28,3⟩)))) else (bif Nat.ble i 887 then (bif Nat.ble i 883 then (bif Nat.ble i 881 then (bif Nat.ble i 880 then ⟨56,30,5,70,32,6⟩ else ⟨64,27,1,70,28,1⟩) else (bif Nat.ble i 882 then ⟨37,15,1,52,17,2⟩ else ⟨163,27,9,178,32,10⟩)) else (bif Nat.ble i 885 then (bif Nat.ble i 884 then ⟨100,15,3,115,17,4⟩ else ⟨211,27,9,226,32,10⟩) else (bif Nat.ble i 886 then ⟨42,39,13,69,44,14⟩ else ⟨12,12,3,19,12,4⟩))) else (bif Nat.ble i 891 then (bif Nat.ble i 889 then (bif Nat.ble i 888 then ⟨40,27,9,54,32,10⟩ else ⟨41,33,5,55,35,6⟩) else (bif Nat.ble i 890 then ⟨37,18,3,44,20,4⟩ else ⟨61,24,4,67,25,4⟩)) else (bif Nat.ble i 893 then (bif Nat.ble i 892 then ⟨68,21,7,83,23,7⟩ else ⟨76,23,3,83,23,4⟩) else (bif Nat.ble i 894 then ⟨5,13,3,19,14,4⟩ else ⟨385,16,1,445,22,6⟩)))))

def boxes28 (i : Nat) : Bounds :=
  (bif Nat.ble i 911 then (bif Nat.ble i 903 then (bif Nat.ble i 899 then (bif Nat.ble i 897 then (bif Nat.ble i 896 then ⟨26,30,5,40,32,6⟩ else ⟨57,27,4,63,28,4⟩) else (bif Nat.ble i 898 then ⟨61,21,1,67,23,2⟩ else ⟨131,27,9,146,32,10⟩)) else (bif Nat.ble i 901 then (bif Nat.ble i 900 then ⟨68,18,1,83,20,2⟩ else ⟨195,27,9,210,32,10⟩) else (bif Nat.ble i 902 then ⟨179,21,5,194,26,6⟩ else ⟨12,27,3,26,32,4⟩))) else (bif Nat.ble i 907 then (bif Nat.ble i 905 then (bif Nat.ble i 904 then ⟨49,27,5,55,29,6⟩ else ⟨179,27,7,194,32,8⟩) else (bif Nat.ble i 906 then ⟨70,45,13,85,49,14⟩ else ⟨290,23,1,321,28,5⟩)) else (bif Nat.ble i 909 then (bif Nat.ble i 908 then ⟨68,18,5,83,20,6⟩ else ⟨76,24,3,83,25,4⟩) else (bif Nat.ble i 910 then ⟨32,39,3,44,44,4⟩ else ⟨52,9,1,67,14,2⟩)))) else (bif Nat.ble i 919 then (bif Nat.ble i 915 then (bif Nat.ble i 913 then (bif Nat.ble i 912 then ⟨147,21,5,162,26,8⟩ else ⟨163,21,5,178,26,8⟩) else (bif Nat.ble i 914 then ⟨21,8,2,25,9,2⟩ else ⟨13,27,1,26,29,2⟩)) else (bif Nat.ble i 917 then (bif Nat.ble i 916 then ⟨22,33,3,28,35,4⟩ else ⟨9,21,3,22,23,4⟩) else (bif Nat.ble i 918 then ⟨101,27,7,115,32,8⟩ else ⟨195,15,1,226,20,4⟩))) else (bif Nat.ble i 923 then (bif Nat.ble i 921 then (bif Nat.ble i 920 then ⟨68,24,3,75,25,3⟩ else ⟨18,42,5,30,44,6⟩) else (bif Nat.ble i 922 then ⟨131,39,1,138,41,1⟩ else ⟨131,39,2,138,41,2⟩)) else (bif Nat.ble i 925 then (bif Nat.ble i 924 then ⟨131,42,1,138,44,1⟩ else ⟨131,42,2,138,44,2⟩) else (bif Nat.ble i 926 then ⟨139,39,1,146,41,1⟩ else ⟨139,39,2,146,41,2⟩)))))

def boxes29 (i : Nat) : Bounds :=
  (bif Nat.ble i 943 then (bif Nat.ble i 935 then (bif Nat.ble i 931 then (bif Nat.ble i 929 then (bif Nat.ble i 928 then ⟨139,42,1,146,44,1⟩ else ⟨139,42,2,146,44,2⟩) else (bif Nat.ble i 930 then ⟨274,36,1,280,38,1⟩ else ⟨274,36,2,280,38,3⟩)) else (bif Nat.ble i 933 then (bif Nat.ble i 932 then ⟨274,39,1,280,41,1⟩ else ⟨274,39,2,280,41,3⟩) else (bif Nat.ble i 934 then ⟨281,36,1,288,38,1⟩ else ⟨281,36,2,288,38,3⟩))) else (bif Nat.ble i 939 then (bif Nat.ble i 937 then (bif Nat.ble i 936 then ⟨281,39,1,288,41,1⟩ else ⟨281,39,2,288,41,3⟩) else (bif Nat.ble i 938 then ⟨45,39,1,57,39,1⟩ else ⟨45,39,2,57,39,2⟩)) else (bif Nat.ble i 941 then (bif Nat.ble i 940 then ⟨45,40,1,57,41,1⟩ else ⟨45,40,2,57,41,2⟩) else (bif Nat.ble i 942 then ⟨58,39,1,70,39,1⟩ else ⟨58,39,2,70,39,2⟩)))) else (bif Nat.ble i 951 then (bif Nat.ble i 947 then (bif Nat.ble i 945 then (bif Nat.ble i 944 then ⟨58,40,1,70,41,1⟩ else ⟨58,40,2,70,41,2⟩) else (bif Nat.ble i 946 then ⟨124,50,4,130,52,4⟩ else ⟨124,50,5,130,52,6⟩)) else (bif Nat.ble i 949 then (bif Nat.ble i 948 then ⟨124,53,4,130,55,4⟩ else ⟨124,53,5,130,55,6⟩) else (bif Nat.ble i 950 then ⟨131,50,4,137,52,4⟩ else ⟨131,50,5,137,52,6⟩))) else (bif Nat.ble i 955 then (bif Nat.ble i 953 then (bif Nat.ble i 952 then ⟨131,53,4,137,55,4⟩ else ⟨131,53,5,137,55,6⟩) else (bif Nat.ble i 954 then ⟨109,62,1,115,64,1⟩ else ⟨109,62,2,115,64,3⟩)) else (bif Nat.ble i 957 then (bif Nat.ble i 956 then ⟨109,65,1,115,67,1⟩ else ⟨109,65,2,115,67,3⟩) else (bif Nat.ble i 958 then ⟨116,62,1,123,64,1⟩ else ⟨116,62,2,123,64,3⟩)))))

def boxes30 (i : Nat) : Bounds :=
  (bif Nat.ble i 975 then (bif Nat.ble i 967 then (bif Nat.ble i 963 then (bif Nat.ble i 961 then (bif Nat.ble i 960 then ⟨116,65,1,123,67,1⟩ else ⟨116,65,2,123,67,3⟩) else (bif Nat.ble i 962 then ⟨227,39,1,234,41,1⟩ else ⟨227,39,2,234,41,2⟩)) else (bif Nat.ble i 965 then (bif Nat.ble i 964 then ⟨227,42,1,234,44,1⟩ else ⟨235,39,1,242,41,1⟩) else (bif Nat.ble i 966 then ⟨235,42,1,242,44,1⟩ else ⟨235,42,2,242,44,2⟩))) else (bif Nat.ble i 971 then (bif Nat.ble i 969 then (bif Nat.ble i 968 then ⟨28,59,1,38,59,1⟩ else ⟨28,59,2,38,59,3⟩) else (bif Nat.ble i 970 then ⟨28,60,1,38,61,1⟩ else ⟨28,60,2,38,61,3⟩)) else (bif Nat.ble i 973 then (bif Nat.ble i 972 then ⟨39,59,1,50,59,1⟩ else ⟨39,59,2,50,59,3⟩) else (bif Nat.ble i 974 then ⟨39,60,1,50,61,1⟩ else ⟨39,60,2,50,61,3⟩)))) else (bif Nat.ble i 983 then (bif Nat.ble i 979 then (bif Nat.ble i 977 then (bif Nat.ble i 976 then ⟨79,62,1,85,64,1⟩ else ⟨79,62,2,85,64,3⟩) else (bif Nat.ble i 978 then ⟨79,65,1,85,67,1⟩ else ⟨79,65,2,85,67,3⟩)) else (bif Nat.ble i 981 then (bif Nat.ble i 980 then ⟨86,62,1,93,64,1⟩ else ⟨86,62,2,93,64,3⟩) else (bif Nat.ble i 982 then ⟨86,65,1,93,67,1⟩ else ⟨86,65,2,93,67,3⟩))) else (bif Nat.ble i 987 then (bif Nat.ble i 985 then (bif Nat.ble i 984 then ⟨183,54,3,189,54,4⟩ else ⟨183,55,1,189,56,2⟩) else (bif Nat.ble i 986 then ⟨183,55,3,189,56,4⟩ else ⟨190,54,1,197,54,2⟩)) else (bif Nat.ble i 989 then (bif Nat.ble i 988 then ⟨190,54,3,197,54,4⟩ else ⟨190,55,1,197,56,2⟩) else (bif Nat.ble i 990 then ⟨190,55,3,197,56,4⟩ else ⟨109,50,1,115,52,1⟩)))))

def boxes31 (i : Nat) : Bounds :=
  (bif Nat.ble i 1007 then (bif Nat.ble i 999 then (bif Nat.ble i 995 then (bif Nat.ble i 993 then (bif Nat.ble i 992 then ⟨109,50,2,115,52,3⟩ else ⟨109,53,1,115,55,1⟩) else (bif Nat.ble i 994 then ⟨109,53,2,115,55,3⟩ else ⟨116,50,1,123,52,1⟩)) else (bif Nat.ble i 997 then (bif Nat.ble i 996 then ⟨116,50,2,123,52,3⟩ else ⟨116,53,1,123,55,1⟩) else (bif Nat.ble i 998 then ⟨116,53,2,123,55,3⟩ else ⟨243,45,1,249,46,1⟩))) else (bif Nat.ble i 1003 then (bif Nat.ble i 1001 then (bif Nat.ble i 1000 then ⟨243,45,2,249,46,2⟩ else ⟨243,47,1,249,49,1⟩) else (bif Nat.ble i 1002 then ⟨243,47,2,249,49,2⟩ else ⟨250,45,1,257,46,1⟩)) else (bif Nat.ble i 1005 then (bif Nat.ble i 1004 then ⟨250,45,2,257,46,2⟩ else ⟨250,47,1,257,49,1⟩) else (bif Nat.ble i 1006 then ⟨250,47,2,257,49,2⟩ else ⟨195,39,1,202,41,1⟩)))) else (bif Nat.ble i 1015 then (bif Nat.ble i 1011 then (bif Nat.ble i 1009 then (bif Nat.ble i 1008 then ⟨195,39,2,202,41,2⟩ else ⟨195,42,1,202,44,1⟩) else (bif Nat.ble i 1010 then ⟨195,42,2,202,44,2⟩ else ⟨203,39,1,210,41,1⟩)) else (bif Nat.ble i 1013 then (bif Nat.ble i 1012 then ⟨203,39,2,210,41,2⟩ else ⟨203,42,1,210,44,1⟩) else (bif Nat.ble i 1014 then ⟨94,68,1,100,69,1⟩ else ⟨94,70,1,100,72,1⟩))) else (bif Nat.ble i 1019 then (bif Nat.ble i 1017 then (bif Nat.ble i 1016 then ⟨101,68,1,108,69,1⟩ else ⟨101,70,1,108,72,1⟩) else (bif Nat.ble i 1018 then ⟨101,70,2,108,72,3⟩ else ⟨116,33,1,122,35,1⟩)) else (bif Nat.ble i 1021 then (bif Nat.ble i 1020 then ⟨116,33,2,122,35,2⟩ else ⟨116,36,1,122,38,1⟩) else (bif Nat.ble i 1022 then ⟨116,36,2,122,38,2⟩ else ⟨123,33,1,130,35,1⟩)))))

def boxes32 (i : Nat) : Bounds :=
  (bif Nat.ble i 1039 then (bif Nat.ble i 1031 then (bif Nat.ble i 1027 then (bif Nat.ble i 1025 then (bif Nat.ble i 1024 then ⟨123,33,2,130,35,2⟩ else ⟨123,36,1,130,38,1⟩) else (bif Nat.ble i 1026 then ⟨123,36,2,130,38,2⟩ else ⟨57,36,1,63,36,1⟩)) else (bif Nat.ble i 1029 then (bif Nat.ble i 1028 then ⟨57,36,2,63,36,2⟩ else ⟨57,37,1,63,38,1⟩) else (bif Nat.ble i 1030 then ⟨57,37,2,63,38,2⟩ else ⟨64,36,1,70,36,1⟩))) else (bif Nat.ble i 1035 then (bif Nat.ble i 1033 then (bif Nat.ble i 1032 then ⟨64,36,2,70,36,2⟩ else ⟨64,37,1,70,38,1⟩) else (bif Nat.ble i 1034 then ⟨64,37,2,70,38,2⟩ else ⟨55,68,4,60,69,4⟩)) else (bif Nat.ble i 1037 then (bif Nat.ble i 1036 then ⟨55,68,5,60,69,6⟩ else ⟨55,70,4,60,72,4⟩) else (bif Nat.ble i 1038 then ⟨55,70,5,60,72,6⟩ else ⟨61,68,4,66,69,4⟩)))) else (bif Nat.ble i 1047 then (bif Nat.ble i 1043 then (bif Nat.ble i 1041 then (bif Nat.ble i 1040 then ⟨61,68,5,66,69,6⟩ else ⟨61,70,4,66,72,4⟩) else (bif Nat.ble i 1042 then ⟨61,70,5,66,72,6⟩ else ⟨211,45,4,218,46,4⟩)) else (bif Nat.ble i 1045 then (bif Nat.ble i 1044 then ⟨211,47,3,218,49,3⟩ else ⟨211,47,4,218,49,4⟩) else (bif Nat.ble i 1046 then ⟨219,45,3,226,46,3⟩ else ⟨219,45,4,226,46,4⟩))) else (bif Nat.ble i 1051 then (bif Nat.ble i 1049 then (bif Nat.ble i 1048 then ⟨219,47,3,226,49,3⟩ else ⟨219,47,4,226,49,4⟩) else (bif Nat.ble i 1050 then ⟨116,33,3,122,35,3⟩ else ⟨116,33,4,122,35,4⟩)) else (bif Nat.ble i 1053 then (bif Nat.ble i 1052 then ⟨116,36,3,122,38,3⟩ else ⟨116,36,4,122,38,4⟩) else (bif Nat.ble i 1054 then ⟨123,33,3,130,35,3⟩ else ⟨123,33,4,130,35,4⟩)))))

def boxes33 (i : Nat) : Bounds :=
  (bif Nat.ble i 1071 then (bif Nat.ble i 1063 then (bif Nat.ble i 1059 then (bif Nat.ble i 1057 then (bif Nat.ble i 1056 then ⟨123,36,3,130,38,3⟩ else ⟨123,36,4,130,38,4⟩) else (bif Nat.ble i 1058 then ⟨19,39,1,31,41,1⟩ else ⟨19,39,2,31,41,2⟩)) else (bif Nat.ble i 1061 then (bif Nat.ble i 1060 then ⟨19,42,1,31,44,1⟩ else ⟨19,42,2,31,44,2⟩) else (bif Nat.ble i 1062 then ⟨32,39,1,44,41,1⟩ else ⟨32,39,2,44,41,2⟩))) else (bif Nat.ble i 1067 then (bif Nat.ble i 1065 then (bif Nat.ble i 1064 then ⟨32,42,1,44,44,1⟩ else ⟨32,42,2,44,44,2⟩) else (bif Nat.ble i 1066 then ⟨94,62,1,100,64,1⟩ else ⟨94,62,2,100,64,3⟩)) else (bif Nat.ble i 1069 then (bif Nat.ble i 1068 then ⟨94,65,1,100,67,1⟩ else ⟨101,62,1,108,64,1⟩) else (bif Nat.ble i 1070 then ⟨101,65,1,108,67,1⟩ else ⟨124,62,1,130,64,1⟩)))) else (bif Nat.ble i 1079 then (bif Nat.ble i 1075 then (bif Nat.ble i 1073 then (bif Nat.ble i 1072 then ⟨124,62,2,130,64,3⟩ else ⟨124,65,1,130,67,1⟩) else (bif Nat.ble i 1074 then ⟨124,65,2,130,67,3⟩ else ⟨131,62,1,137,64,1⟩)) else (bif Nat.ble i 1077 then (bif Nat.ble i 1076 then ⟨131,62,2,137,64,3⟩ else ⟨131,65,1,137,67,1⟩) else (bif Nat.ble i 1078 then ⟨131,65,2,137,67,3⟩ else ⟨138,54,1,144,54,2⟩))) else (bif Nat.ble i 1083 then (bif Nat.ble i 1081 then (bif Nat.ble i 1080 then ⟨138,54,3,144,54,4⟩ else ⟨138,55,1,144,56,2⟩) else (bif Nat.ble i 1082 then ⟨138,55,3,144,56,4⟩ else ⟨145,54,1,152,54,2⟩)) else (bif Nat.ble i 1085 then (bif Nat.ble i 1084 then ⟨145,54,3,152,54,4⟩ else ⟨145,55,1,152,56,2⟩) else (bif Nat.ble i 1086 then ⟨145,55,3,152,56,4⟩ else ⟨116,27,1,122,29,1⟩)))))

def boxes34 (i : Nat) : Bounds :=
  (bif Nat.ble i 1103 then (bif Nat.ble i 1095 then (bif Nat.ble i 1091 then (bif Nat.ble i 1089 then (bif Nat.ble i 1088 then ⟨116,27,2,122,29,2⟩ else ⟨116,30,1,122,32,1⟩) else (bif Nat.ble i 1090 then ⟨116,30,2,122,32,2⟩ else ⟨123,27,1,130,29,1⟩)) else (bif Nat.ble i 1093 then (bif Nat.ble i 1092 then ⟨123,27,2,130,29,2⟩ else ⟨123,30,1,130,32,1⟩) else (bif Nat.ble i 1094 then ⟨123,30,2,130,32,2⟩ else ⟨179,39,3,186,41,3⟩))) else (bif Nat.ble i 1099 then (bif Nat.ble i 1097 then (bif Nat.ble i 1096 then ⟨179,39,4,186,41,4⟩ else ⟨179,42,3,186,44,3⟩) else (bif Nat.ble i 1098 then ⟨179,42,4,186,44,4⟩ else ⟨187,39,3,194,41,3⟩)) else (bif Nat.ble i 1101 then (bif Nat.ble i 1100 then ⟨187,39,4,194,41,4⟩ else ⟨187,42,3,194,44,3⟩) else (bif Nat.ble i 1102 then ⟨187,42,4,194,44,4⟩ else ⟨227,39,4,234,41,4⟩)))) else (bif Nat.ble i 1111 then (bif Nat.ble i 1107 then (bif Nat.ble i 1105 then (bif Nat.ble i 1104 then ⟨227,42,3,234,44,3⟩ else ⟨227,42,4,234,44,4⟩) else (bif Nat.ble i 1106 then ⟨235,39,3,242,41,3⟩ else ⟨235,39,4,242,41,4⟩)) else (bif Nat.ble i 1109 then (bif Nat.ble i 1108 then ⟨235,42,3,242,44,3⟩ else ⟨235,42,4,242,44,4⟩) else (bif Nat.ble i 1110 then ⟨211,45,1,218,46,1⟩ else ⟨211,45,2,218,46,2⟩))) else (bif Nat.ble i 1115 then (bif Nat.ble i 1113 then (bif Nat.ble i 1112 then ⟨211,47,1,218,49,1⟩ else ⟨211,47,2,218,49,2⟩) else (bif Nat.ble i 1114 then ⟨219,45,1,226,46,1⟩ else ⟨219,45,2,226,46,2⟩)) else (bif Nat.ble i 1117 then (bif Nat.ble i 1116 then ⟨219,47,1,226,49,1⟩ else ⟨219,47,2,226,49,2⟩) else (bif Nat.ble i 1118 then ⟨51,50,1,57,52,1⟩ else ⟨51,50,2,57,52,3⟩)))))

def boxes35 (i : Nat) : Bounds :=
  (bif Nat.ble i 1135 then (bif Nat.ble i 1127 then (bif Nat.ble i 1123 then (bif Nat.ble i 1121 then (bif Nat.ble i 1120 then ⟨51,53,1,57,55,1⟩ else ⟨51,53,2,57,55,3⟩) else (bif Nat.ble i 1122 then ⟨58,50,1,64,52,1⟩ else ⟨58,50,2,64,52,3⟩)) else (bif Nat.ble i 1125 then (bif Nat.ble i 1124 then ⟨58,53,1,64,55,1⟩ else ⟨58,53,2,64,55,3⟩) else (bif Nat.ble i 1126 then ⟨198,50,3,204,51,4⟩ else ⟨198,52,1,204,53,2⟩))) else (bif Nat.ble i 1131 then (bif Nat.ble i 1129 then (bif Nat.ble i 1128 then ⟨198,52,3,204,53,4⟩ else ⟨205,50,1,212,51,2⟩) else (bif Nat.ble i 1130 then ⟨205,50,3,212,51,4⟩ else ⟨205,52,1,212,53,2⟩)) else (bif Nat.ble i 1133 then (bif Nat.ble i 1132 then ⟨205,52,3,212,53,4⟩ else ⟨138,57,3,144,58,4⟩) else (bif Nat.ble i 1134 then ⟨138,59,1,144,60,2⟩ else ⟨138,59,3,144,60,4⟩)))) else (bif Nat.ble i 1143 then (bif Nat.ble i 1139 then (bif Nat.ble i 1137 then (bif Nat.ble i 1136 then ⟨145,57,1,152,58,2⟩ else ⟨145,57,3,152,58,4⟩) else (bif Nat.ble i 1138 then ⟨145,59,1,152,60,2⟩ else ⟨145,59,3,152,60,4⟩)) else (bif Nat.ble i 1141 then (bif Nat.ble i 1140 then ⟨163,33,1,170,35,1⟩ else ⟨163,33,2,170,35,2⟩) else (bif Nat.ble i 1142 then ⟨163,36,1,170,38,1⟩ else ⟨163,36,2,170,38,2⟩))) else (bif Nat.ble i 1147 then (bif Nat.ble i 1145 then (bif Nat.ble i 1144 then ⟨171,33,1,178,35,1⟩ else ⟨171,33,2,178,35,2⟩) else (bif Nat.ble i 1146 then ⟨171,36,1,178,38,1⟩ else ⟨171,36,2,178,38,2⟩)) else (bif Nat.ble i 1149 then (bif Nat.ble i 1148 then ⟨168,57,1,174,58,1⟩ else ⟨168,57,2,174,58,2⟩) else (bif Nat.ble i 1150 then ⟨168,59,1,174,60,1⟩ else ⟨168,59,2,174,60,2⟩)))))

def boxes36 (i : Nat) : Bounds :=
  (bif Nat.ble i 1167 then (bif Nat.ble i 1159 then (bif Nat.ble i 1155 then (bif Nat.ble i 1153 then (bif Nat.ble i 1152 then ⟨175,57,1,182,58,1⟩ else ⟨175,57,2,182,58,2⟩) else (bif Nat.ble i 1154 then ⟨175,59,1,182,60,1⟩ else ⟨175,59,2,182,60,2⟩)) else (bif Nat.ble i 1157 then (bif Nat.ble i 1156 then ⟨227,45,1,234,46,1⟩ else ⟨227,47,1,234,49,1⟩) else (bif Nat.ble i 1158 then ⟨227,47,2,234,49,2⟩ else ⟨235,45,1,242,46,1⟩))) else (bif Nat.ble i 1163 then (bif Nat.ble i 1161 then (bif Nat.ble i 1160 then ⟨235,45,2,242,46,2⟩ else ⟨235,47,1,242,49,1⟩) else (bif Nat.ble i 1162 then ⟨235,47,2,242,49,2⟩ else ⟨147,45,1,154,46,1⟩)) else (bif Nat.ble i 1165 then (bif Nat.ble i 1164 then ⟨147,45,2,154,46,2⟩ else ⟨147,47,1,154,49,1⟩) else (bif Nat.ble i 1166 then ⟨155,45,1,162,46,1⟩ else ⟨155,45,2,162,46,2⟩)))) else (bif Nat.ble i 1175 then (bif Nat.ble i 1171 then (bif Nat.ble i 1169 then (bif Nat.ble i 1168 then ⟨155,47,1,162,49,1⟩ else ⟨51,56,1,57,58,1⟩) else (bif Nat.ble i 1170 then ⟨51,56,2,57,58,3⟩ else ⟨51,59,1,57,61,1⟩)) else (bif Nat.ble i 1173 then (bif Nat.ble i 1172 then ⟨51,59,2,57,61,3⟩ else ⟨58,56,1,64,58,1⟩) else (bif Nat.ble i 1174 then ⟨58,56,2,64,58,3⟩ else ⟨58,59,1,64,61,1⟩))) else (bif Nat.ble i 1179 then (bif Nat.ble i 1177 then (bif Nat.ble i 1176 then ⟨58,59,2,64,61,3⟩ else ⟨54,62,1,65,62,1⟩) else (bif Nat.ble i 1178 then ⟨54,62,2,65,62,3⟩ else ⟨54,63,1,65,64,1⟩)) else (bif Nat.ble i 1181 then (bif Nat.ble i 1180 then ⟨54,63,2,65,64,3⟩ else ⟨66,62,1,78,62,1⟩) else (bif Nat.ble i 1182 then ⟨66,62,2,78,62,3⟩ else ⟨66,63,1,78,64,1⟩)))))

def boxes37 (i : Nat) : Bounds :=
  (bif Nat.ble i 1199 then (bif Nat.ble i 1191 then (bif Nat.ble i 1187 then (bif Nat.ble i 1185 then (bif Nat.ble i 1184 then ⟨66,63,2,78,64,3⟩ else ⟨101,45,1,107,46,1⟩) else (bif Nat.ble i 1186 then ⟨101,45,2,107,46,2⟩ else ⟨101,47,1,107,49,1⟩)) else (bif Nat.ble i 1189 then (bif Nat.ble i 1188 then ⟨101,47,2,107,49,2⟩ else ⟨108,45,1,115,46,1⟩) else (bif Nat.ble i 1190 then ⟨108,45,2,115,46,2⟩ else ⟨108,47,1,115,49,1⟩))) else (bif Nat.ble i 1195 then (bif Nat.ble i 1193 then (bif Nat.ble i 1192 then ⟨108,47,2,115,49,2⟩ else ⟨86,36,1,92,36,1⟩) else (bif Nat.ble i 1194 then ⟨86,36,2,92,36,2⟩ else ⟨86,37,1,92,38,1⟩)) else (bif Nat.ble i 1197 then (bif Nat.ble i 1196 then ⟨86,37,2,92,38,2⟩ else ⟨93,36,1,100,36,1⟩) else (bif Nat.ble i 1198 then ⟨93,36,2,100,36,2⟩ else ⟨93,37,1,100,38,1⟩)))) else (bif Nat.ble i 1207 then (bif Nat.ble i 1203 then (bif Nat.ble i 1201 then (bif Nat.ble i 1200 then ⟨93,37,2,100,38,2⟩ else ⟨116,45,1,122,46,1⟩) else (bif Nat.ble i 1202 then ⟨116,45,2,122,46,2⟩ else ⟨116,47,1,122,49,1⟩)) else (bif Nat.ble i 1205 then (bif Nat.ble i 1204 then ⟨116,47,2,122,49,2⟩ else ⟨123,45,1,130,46,1⟩) else (bif Nat.ble i 1206 then ⟨123,45,2,130,46,2⟩ else ⟨123,47,1,130,49,1⟩))) else (bif Nat.ble i 1211 then (bif Nat.ble i 1209 then (bif Nat.ble i 1208 then ⟨123,47,2,130,49,2⟩ else ⟨243,39,6,249,41,6⟩) else (bif Nat.ble i 1210 then ⟨243,42,5,249,44,5⟩ else ⟨243,42,6,249,44,6⟩)) else (bif Nat.ble i 1213 then (bif Nat.ble i 1212 then ⟨250,39,5,257,41,5⟩ else ⟨250,39,6,257,41,6⟩) else (bif Nat.ble i 1214 then ⟨250,42,5,257,44,5⟩ else ⟨250,42,6,257,44,6⟩)))))

def boxes38 (i : Nat) : Bounds :=
  (bif Nat.ble i 1231 then (bif Nat.ble i 1223 then (bif Nat.ble i 1219 then (bif Nat.ble i 1217 then (bif Nat.ble i 1216 then ⟨109,56,1,115,58,1⟩ else ⟨109,56,2,115,58,3⟩) else (bif Nat.ble i 1218 then ⟨109,59,1,115,61,1⟩ else ⟨109,59,2,115,61,3⟩)) else (bif Nat.ble i 1221 then (bif Nat.ble i 1220 then ⟨116,56,1,123,58,1⟩ else ⟨116,56,2,123,58,3⟩) else (bif Nat.ble i 1222 then ⟨116,59,1,123,61,1⟩ else ⟨116,59,2,123,61,3⟩))) else (bif Nat.ble i 1227 then (bif Nat.ble i 1225 then (bif Nat.ble i 1224 then ⟨243,39,1,249,41,1⟩ else ⟨243,42,1,249,44,1⟩) else (bif Nat.ble i 1226 then ⟨243,42,2,249,44,2⟩ else ⟨250,39,1,257,41,1⟩)) else (bif Nat.ble i 1229 then (bif Nat.ble i 1228 then ⟨250,42,1,257,44,1⟩ else ⟨250,42,2,257,44,2⟩) else (bif Nat.ble i 1230 then ⟨109,50,4,115,52,4⟩ else ⟨109,50,5,115,52,6⟩)))) else (bif Nat.ble i 1239 then (bif Nat.ble i 1235 then (bif Nat.ble i 1233 then (bif Nat.ble i 1232 then ⟨109,53,4,115,55,4⟩ else ⟨109,53,5,115,55,6⟩) else (bif Nat.ble i 1234 then ⟨116,50,4,123,52,4⟩ else ⟨116,50,5,123,52,6⟩)) else (bif Nat.ble i 1237 then (bif Nat.ble i 1236 then ⟨116,53,4,123,55,4⟩ else ⟨116,53,5,123,55,6⟩) else (bif Nat.ble i 1238 then ⟨183,57,1,189,58,1⟩ else ⟨183,57,2,189,58,2⟩))) else (bif Nat.ble i 1243 then (bif Nat.ble i 1241 then (bif Nat.ble i 1240 then ⟨183,59,1,189,60,1⟩ else ⟨183,59,2,189,60,2⟩) else (bif Nat.ble i 1242 then ⟨190,57,1,197,58,1⟩ else ⟨190,57,2,197,58,2⟩)) else (bif Nat.ble i 1245 then (bif Nat.ble i 1244 then ⟨190,59,1,197,60,1⟩ else ⟨190,59,2,197,60,2⟩) else (bif Nat.ble i 1246 then ⟨124,50,1,130,52,1⟩ else ⟨124,50,2,130,52,3⟩)))))

def boxes39 (i : Nat) : Bounds :=
  (bif Nat.ble i 1263 then (bif Nat.ble i 1255 then (bif Nat.ble i 1251 then (bif Nat.ble i 1249 then (bif Nat.ble i 1248 then ⟨124,53,1,130,55,1⟩ else ⟨124,53,2,130,55,3⟩) else (bif Nat.ble i 1250 then ⟨131,50,1,137,52,1⟩ else ⟨131,50,2,137,52,3⟩)) else (bif Nat.ble i 1253 then (bif Nat.ble i 1252 then ⟨131,53,1,137,55,1⟩ else ⟨131,53,2,137,55,3⟩) else (bif Nat.ble i 1254 then ⟨163,45,1,170,46,1⟩ else ⟨163,45,2,170,46,2⟩))) else (bif Nat.ble i 1259 then (bif Nat.ble i 1257 then (bif Nat.ble i 1256 then ⟨163,47,1,170,49,1⟩ else ⟨163,47,2,170,49,2⟩) else (bif Nat.ble i 1258 then ⟨171,45,1,178,46,1⟩ else ⟨171,45,2,178,46,2⟩)) else (bif Nat.ble i 1261 then (bif Nat.ble i 1260 then ⟨171,47,1,178,49,1⟩ else ⟨179,45,1,186,46,1⟩) else (bif Nat.ble i 1262 then ⟨179,45,2,186,46,2⟩ else ⟨179,47,1,186,49,1⟩)))) else (bif Nat.ble i 1271 then (bif Nat.ble i 1267 then (bif Nat.ble i 1265 then (bif Nat.ble i 1264 then ⟨179,47,2,186,49,2⟩ else ⟨187,45,1,194,46,1⟩) else (bif Nat.ble i 1266 then ⟨187,45,2,194,46,2⟩ else ⟨187,47,1,194,49,1⟩)) else (bif Nat.ble i 1269 then (bif Nat.ble i 1268 then ⟨187,47,2,194,49,2⟩ else ⟨211,39,1,218,41,1⟩) else (bif Nat.ble i 1270 then ⟨211,39,2,218,41,2⟩ else ⟨211,42,1,218,44,1⟩))) else (bif Nat.ble i 1275 then (bif Nat.ble i 1273 then (bif Nat.ble i 1272 then ⟨219,39,1,226,41,1⟩ else ⟨219,42,1,226,44,1⟩) else (bif Nat.ble i 1274 then ⟨45,45,1,57,46,1⟩ else ⟨45,45,2,57,46,2⟩)) else (bif Nat.ble i 1277 then (bif Nat.ble i 1276 then ⟨45,47,1,57,49,1⟩ else ⟨45,47,2,57,49,2⟩) else (bif Nat.ble i 1278 then ⟨58,45,1,70,46,1⟩ else ⟨58,45,2,70,46,2⟩)))))

def boxes40 (i : Nat) : Bounds :=
  (bif Nat.ble i 1295 then (bif Nat.ble i 1287 then (bif Nat.ble i 1283 then (bif Nat.ble i 1281 then (bif Nat.ble i 1280 then ⟨58,47,1,70,49,1⟩ else ⟨58,47,2,70,49,2⟩) else (bif Nat.ble i 1282 then ⟨131,21,1,138,23,1⟩ else ⟨131,21,2,138,23,2⟩)) else (bif Nat.ble i 1285 then (bif Nat.ble i 1284 then ⟨131,24,1,138,26,1⟩ else ⟨131,24,2,138,26,2⟩) else (bif Nat.ble i 1286 then ⟨139,21,1,146,23,1⟩ else ⟨139,21,2,146,23,2⟩))) else (bif Nat.ble i 1291 then (bif Nat.ble i 1289 then (bif Nat.ble i 1288 then ⟨139,24,1,146,26,1⟩ else ⟨139,24,2,146,26,2⟩) else (bif Nat.ble i 1290 then ⟨22,50,4,28,52,4⟩ else ⟨22,50,5,28,52,6⟩)) else (bif Nat.ble i 1293 then (bif Nat.ble i 1292 then ⟨22,53,4,28,55,4⟩ else ⟨22,53,5,28,55,6⟩) else (bif Nat.ble i 1294 then ⟨29,50,4,36,52,4⟩ else ⟨29,50,5,36,52,6⟩)))) else (bif Nat.ble i 1303 then (bif Nat.ble i 1299 then (bif Nat.ble i 1297 then (bif Nat.ble i 1296 then ⟨29,53,4,36,55,4⟩ else ⟨29,53,5,36,55,6⟩) else (bif Nat.ble i 1298 then ⟨227,39,6,234,41,6⟩ else ⟨227,42,5,234,44,5⟩)) else (bif Nat.ble i 1301 then (bif Nat.ble i 1300 then ⟨227,42,6,234,44,6⟩ else ⟨235,39,5,242,41,5⟩) else (bif Nat.ble i 1302 then ⟨235,39,6,242,41,6⟩ else ⟨235,42,5,242,44,5⟩))) else (bif Nat.ble i 1307 then (bif Nat.ble i 1305 then (bif Nat.ble i 1304 then ⟨235,42,6,242,44,6⟩ else ⟨179,33,1,186,35,1⟩) else (bif Nat.ble i 1306 then ⟨179,33,2,186,35,2⟩ else ⟨179,36,1,186,38,1⟩)) else (bif Nat.ble i 1309 then (bif Nat.ble i 1308 then ⟨179,36,2,186,38,2⟩ else ⟨187,33,1,194,35,1⟩) else (bif Nat.ble i 1310 then ⟨187,33,2,194,35,2⟩ else ⟨187,36,1,194,38,1⟩)))))

def boxes41 (i : Nat) : Bounds :=
  (bif Nat.ble i 1327 then (bif Nat.ble i 1319 then (bif Nat.ble i 1315 then (bif Nat.ble i 1313 then (bif Nat.ble i 1312 then ⟨187,36,2,194,38,2⟩ else ⟨65,56,1,71,58,1⟩) else (bif Nat.ble i 1314 then ⟨65,56,2,71,58,3⟩ else ⟨65,59,1,71,61,1⟩)) else (bif Nat.ble i 1317 then (bif Nat.ble i 1316 then ⟨65,59,2,71,61,3⟩ else ⟨72,56,1,78,58,1⟩) else (bif Nat.ble i 1318 then ⟨72,56,2,78,58,3⟩ else ⟨72,59,1,78,61,1⟩))) else (bif Nat.ble i 1323 then (bif Nat.ble i 1321 then (bif Nat.ble i 1320 then ⟨72,59,2,78,61,3⟩ else ⟨320,29,1,334,30,2⟩) else (bif Nat.ble i 1322 then ⟨320,29,3,334,30,4⟩ else ⟨320,31,1,334,32,2⟩)) else (bif Nat.ble i 1325 then (bif Nat.ble i 1324 then ⟨320,31,3,334,32,4⟩ else ⟨335,29,1,350,30,2⟩) else (bif Nat.ble i 1326 then ⟨335,29,3,350,30,4⟩ else ⟨335,31,1,350,32,2⟩)))) else (bif Nat.ble i 1335 then (bif Nat.ble i 1331 then (bif Nat.ble i 1329 then (bif Nat.ble i 1328 then ⟨335,31,3,350,32,4⟩ else ⟨147,45,3,154,46,3⟩) else (bif Nat.ble i 1330 then ⟨147,45,4,154,46,4⟩ else ⟨147,47,3,154,49,3⟩)) else (bif Nat.ble i 1333 then (bif Nat.ble i 1332 then ⟨147,47,4,154,49,4⟩ else ⟨155,45,3,162,46,3⟩) else (bif Nat.ble i 1334 then ⟨155,45,4,162,46,4⟩ else ⟨155,47,3,162,49,3⟩))) else (bif Nat.ble i 1339 then (bif Nat.ble i 1337 then (bif Nat.ble i 1336 then ⟨155,47,4,162,49,4⟩ else ⟨86,33,1,92,33,1⟩) else (bif Nat.ble i 1338 then ⟨86,33,2,92,33,2⟩ else ⟨86,34,1,92,35,1⟩)) else (bif Nat.ble i 1341 then (bif Nat.ble i 1340 then ⟨86,34,2,92,35,2⟩ else ⟨93,33,1,100,33,1⟩) else (bif Nat.ble i 1342 then ⟨93,33,2,100,33,2⟩ else ⟨93,34,1,100,35,1⟩)))))

def boxes42 (i : Nat) : Bounds :=
  (bif Nat.ble i 1359 then (bif Nat.ble i 1351 then (bif Nat.ble i 1347 then (bif Nat.ble i 1345 then (bif Nat.ble i 1344 then ⟨93,34,2,100,35,2⟩ else ⟨147,33,3,154,35,3⟩) else (bif Nat.ble i 1346 then ⟨147,33,4,154,35,4⟩ else ⟨147,36,3,154,38,3⟩)) else (bif Nat.ble i 1349 then (bif Nat.ble i 1348 then ⟨147,36,4,154,38,4⟩ else ⟨155,33,3,162,35,3⟩) else (bif Nat.ble i 1350 then ⟨155,33,4,162,35,4⟩ else ⟨155,36,3,162,38,3⟩))) else (bif Nat.ble i 1355 then (bif Nat.ble i 1353 then (bif Nat.ble i 1352 then ⟨155,36,4,162,38,4⟩ else ⟨168,50,3,174,51,4⟩) else (bif Nat.ble i 1354 then ⟨168,52,1,174,53,2⟩ else ⟨168,52,3,174,53,4⟩)) else (bif Nat.ble i 1357 then (bif Nat.ble i 1356 then ⟨175,50,1,182,51,2⟩ else ⟨175,50,3,182,51,4⟩) else (bif Nat.ble i 1358 then ⟨175,52,1,182,53,2⟩ else ⟨175,52,3,182,53,4⟩)))) else (bif Nat.ble i 1367 then (bif Nat.ble i 1363 then (bif Nat.ble i 1361 then (bif Nat.ble i 1360 then ⟨213,50,1,219,51,1⟩ else ⟨213,50,2,219,51,2⟩) else (bif Nat.ble i 1362 then ⟨213,52,1,219,53,1⟩ else ⟨213,52,2,219,53,2⟩)) else (bif Nat.ble i 1365 then (bif Nat.ble i 1364 then ⟨220,50,1,227,51,1⟩ else ⟨220,50,2,227,51,2⟩) else (bif Nat.ble i 1366 then ⟨220,52,1,227,53,1⟩ else ⟨220,52,2,227,53,2⟩))) else (bif Nat.ble i 1371 then (bif Nat.ble i 1369 then (bif Nat.ble i 1368 then ⟨131,27,1,138,29,1⟩ else ⟨131,27,2,138,29,2⟩) else (bif Nat.ble i 1370 then ⟨131,30,1,138,32,1⟩ else ⟨131,30,2,138,32,2⟩)) else (bif Nat.ble i 1373 then (bif Nat.ble i 1372 then ⟨139,27,1,146,29,1⟩ else ⟨139,27,2,146,29,2⟩) else (bif Nat.ble i 1374 then ⟨139,30,1,146,32,1⟩ else ⟨139,30,2,146,32,2⟩)))))

def boxes43 (i : Nat) : Bounds :=
  (bif Nat.ble i 1391 then (bif Nat.ble i 1383 then (bif Nat.ble i 1379 then (bif Nat.ble i 1377 then (bif Nat.ble i 1376 then ⟨153,50,1,159,51,2⟩ else ⟨153,50,3,159,51,4⟩) else (bif Nat.ble i 1378 then ⟨153,52,1,159,53,2⟩ else ⟨153,52,3,159,53,4⟩)) else (bif Nat.ble i 1381 then (bif Nat.ble i 1380 then ⟨160,50,1,167,51,2⟩ else ⟨160,50,3,167,51,4⟩) else (bif Nat.ble i 1382 then ⟨160,52,1,167,53,2⟩ else ⟨160,52,3,167,53,4⟩))) else (bif Nat.ble i 1387 then (bif Nat.ble i 1385 then (bif Nat.ble i 1384 then ⟨258,36,5,265,38,6⟩ else ⟨258,39,4,265,41,4⟩) else (bif Nat.ble i 1386 then ⟨258,39,5,265,41,6⟩ else ⟨266,36,4,273,38,4⟩)) else (bif Nat.ble i 1389 then (bif Nat.ble i 1388 then ⟨266,36,5,273,38,6⟩ else ⟨266,39,4,273,41,4⟩) else (bif Nat.ble i 1390 then ⟨266,39,5,273,41,6⟩ else ⟨38,79,4,49,81,4⟩)))) else (bif Nat.ble i 1399 then (bif Nat.ble i 1395 then (bif Nat.ble i 1393 then (bif Nat.ble i 1392 then ⟨38,82,3,49,84,3⟩ else ⟨38,82,4,49,84,4⟩) else (bif Nat.ble i 1394 then ⟨50,79,3,61,81,3⟩ else ⟨50,79,4,61,81,4⟩)) else (bif Nat.ble i 1397 then (bif Nat.ble i 1396 then ⟨50,82,3,61,84,3⟩ else ⟨50,82,4,61,84,4⟩) else (bif Nat.ble i 1398 then ⟨61,73,3,72,75,3⟩ else ⟨61,73,4,72,75,4⟩))) else (bif Nat.ble i 1403 then (bif Nat.ble i 1401 then (bif Nat.ble i 1400 then ⟨61,76,3,72,78,3⟩ else ⟨61,76,4,72,78,4⟩) else (bif Nat.ble i 1402 then ⟨73,73,3,85,75,3⟩ else ⟨73,73,4,85,75,4⟩)) else (bif Nat.ble i 1405 then (bif Nat.ble i 1404 then ⟨73,76,3,85,78,3⟩ else ⟨73,76,4,85,78,4⟩) else (bif Nat.ble i 1406 then ⟨138,64,1,145,65,1⟩ else ⟨138,64,2,145,65,2⟩)))))

def boxes44 (i : Nat) : Bounds :=
  (bif Nat.ble i 1423 then (bif Nat.ble i 1415 then (bif Nat.ble i 1411 then (bif Nat.ble i 1409 then (bif Nat.ble i 1408 then ⟨138,66,1,145,67,1⟩ else ⟨138,66,2,145,67,2⟩) else (bif Nat.ble i 1410 then ⟨146,64,1,154,65,1⟩ else ⟨146,64,2,154,65,2⟩)) else (bif Nat.ble i 1413 then (bif Nat.ble i 1412 then ⟨146,66,1,154,67,1⟩ else ⟨146,66,2,154,67,2⟩) else (bif Nat.ble i 1414 then ⟨131,33,1,138,35,1⟩ else ⟨131,33,2,138,35,2⟩))) else (bif Nat.ble i 1419 then (bif Nat.ble i 1417 then (bif Nat.ble i 1416 then ⟨131,36,1,138,38,1⟩ else ⟨131,36,2,138,38,2⟩) else (bif Nat.ble i 1418 then ⟨139,33,1,146,35,1⟩ else ⟨139,33,2,146,35,2⟩)) else (bif Nat.ble i 1421 then (bif Nat.ble i 1420 then ⟨139,36,1,146,38,1⟩ else ⟨139,36,2,146,38,2⟩) else (bif Nat.ble i 1422 then ⟨65,50,1,71,52,1⟩ else ⟨65,50,2,71,52,3⟩)))) else (bif Nat.ble i 1431 then (bif Nat.ble i 1427 then (bif Nat.ble i 1425 then (bif Nat.ble i 1424 then ⟨65,53,1,71,55,1⟩ else ⟨65,53,2,71,55,3⟩) else (bif Nat.ble i 1426 then ⟨72,50,1,78,52,1⟩ else ⟨72,50,2,78,52,3⟩)) else (bif Nat.ble i 1429 then (bif Nat.ble i 1428 then ⟨72,53,1,78,55,1⟩ else ⟨72,53,2,78,55,3⟩) else (bif Nat.ble i 1430 then ⟨86,73,1,98,75,1⟩ else ⟨86,73,2,98,75,2⟩))) else (bif Nat.ble i 1435 then (bif Nat.ble i 1433 then (bif Nat.ble i 1432 then ⟨86,76,1,98,78,1⟩ else ⟨86,76,2,98,78,2⟩) else (bif Nat.ble i 1434 then ⟨99,73,1,111,75,1⟩ else ⟨99,73,2,111,75,2⟩)) else (bif Nat.ble i 1437 then (bif Nat.ble i 1436 then ⟨99,76,1,111,78,1⟩ else ⟨99,76,2,111,78,2⟩) else (bif Nat.ble i 1438 then ⟨101,30,1,107,30,1⟩ else ⟨101,30,2,107,30,2⟩)))))

def boxes45 (i : Nat) : Bounds :=
  (bif Nat.ble i 1455 then (bif Nat.ble i 1447 then (bif Nat.ble i 1443 then (bif Nat.ble i 1441 then (bif Nat.ble i 1440 then ⟨101,31,1,107,32,1⟩ else ⟨101,31,2,107,32,2⟩) else (bif Nat.ble i 1442 then ⟨108,30,1,115,30,1⟩ else ⟨108,30,2,115,30,2⟩)) else (bif Nat.ble i 1445 then (bif Nat.ble i 1444 then ⟨108,31,1,115,32,1⟩ else ⟨108,31,2,115,32,2⟩) else (bif Nat.ble i 1446 then ⟨71,45,1,77,46,1⟩ else ⟨71,45,2,77,46,2⟩))) else (bif Nat.ble i 1451 then (bif Nat.ble i 1449 then (bif Nat.ble i 1448 then ⟨71,47,1,77,49,1⟩ else ⟨71,47,2,77,49,2⟩) else (bif Nat.ble i 1450 then ⟨78,45,1,85,46,1⟩ else ⟨78,45,2,85,46,2⟩)) else (bif Nat.ble i 1453 then (bif Nat.ble i 1452 then ⟨78,47,1,85,49,1⟩ else ⟨78,47,2,85,49,2⟩) else (bif Nat.ble i 1454 then ⟨153,57,3,159,58,4⟩ else ⟨153,59,1,159,60,2⟩)))) else (bif Nat.ble i 1463 then (bif Nat.ble i 1459 then (bif Nat.ble i 1457 then (bif Nat.ble i 1456 then ⟨153,59,3,159,60,4⟩ else ⟨160,57,1,167,58,2⟩) else (bif Nat.ble i 1458 then ⟨160,57,3,167,58,4⟩ else ⟨160,59,1,167,60,2⟩)) else (bif Nat.ble i 1461 then (bif Nat.ble i 1460 then ⟨160,59,3,167,60,4⟩ else ⟨211,39,3,218,41,3⟩) else (bif Nat.ble i 1462 then ⟨211,39,4,218,41,4⟩ else ⟨211,42,3,218,44,3⟩))) else (bif Nat.ble i 1467 then (bif Nat.ble i 1465 then (bif Nat.ble i 1464 then ⟨211,42,4,218,44,4⟩ else ⟨219,39,3,226,41,3⟩) else (bif Nat.ble i 1466 then ⟨219,39,4,226,41,4⟩ else ⟨219,42,3,226,44,3⟩)) else (bif Nat.ble i 1469 then (bif Nat.ble i 1468 then ⟨219,42,4,226,44,4⟩ else ⟨147,39,1,154,41,1⟩) else (bif Nat.ble i 1470 then ⟨147,39,2,154,41,2⟩ else ⟨147,42,1,154,44,1⟩)))))

def boxes46 (i : Nat) : Bounds :=
  (bif Nat.ble i 1487 then (bif Nat.ble i 1479 then (bif Nat.ble i 1475 then (bif Nat.ble i 1473 then (bif Nat.ble i 1472 then ⟨147,42,2,154,44,2⟩ else ⟨155,39,1,162,41,1⟩) else (bif Nat.ble i 1474 then ⟨155,39,2,162,41,2⟩ else ⟨155,42,1,162,44,1⟩)) else (bif Nat.ble i 1477 then (bif Nat.ble i 1476 then ⟨155,42,2,162,44,2⟩ else ⟨183,50,3,189,51,4⟩) else (bif Nat.ble i 1478 then ⟨183,52,1,189,53,2⟩ else ⟨183,52,3,189,53,4⟩))) else (bif Nat.ble i 1483 then (bif Nat.ble i 1481 then (bif Nat.ble i 1480 then ⟨190,50,1,197,51,2⟩ else ⟨190,50,3,197,51,4⟩) else (bif Nat.ble i 1482 then ⟨190,52,1,197,53,2⟩ else ⟨190,52,3,197,53,4⟩)) else (bif Nat.ble i 1485 then (bif Nat.ble i 1484 then ⟨109,68,1,115,69,1⟩ else ⟨109,68,2,115,69,3⟩) else (bif Nat.ble i 1486 then ⟨109,70,1,115,72,1⟩ else ⟨109,70,2,115,72,3⟩)))) else (bif Nat.ble i 1495 then (bif Nat.ble i 1491 then (bif Nat.ble i 1489 then (bif Nat.ble i 1488 then ⟨116,68,1,123,69,1⟩ else ⟨116,68,2,123,69,3⟩) else (bif Nat.ble i 1490 then ⟨116,70,1,123,72,1⟩ else ⟨116,70,2,123,72,3⟩)) else (bif Nat.ble i 1493 then (bif Nat.ble i 1492 then ⟨163,39,1,170,41,1⟩ else ⟨163,39,2,170,41,2⟩) else (bif Nat.ble i 1494 then ⟨163,42,1,170,44,1⟩ else ⟨163,42,2,170,44,2⟩))) else (bif Nat.ble i 1499 then (bif Nat.ble i 1497 then (bif Nat.ble i 1496 then ⟨171,39,1,178,41,1⟩ else ⟨171,39,2,178,41,2⟩) else (bif Nat.ble i 1498 then ⟨171,42,1,178,44,1⟩ else ⟨101,39,1,107,41,1⟩)) else (bif Nat.ble i 1501 then (bif Nat.ble i 1500 then ⟨101,39,2,107,41,2⟩ else ⟨101,42,1,107,44,1⟩) else (bif Nat.ble i 1502 then ⟨101,42,2,107,44,2⟩ else ⟨108,39,1,115,41,1⟩)))))

def boxes47 (i : Nat) : Bounds :=
  (bif Nat.ble i 1519 then (bif Nat.ble i 1511 then (bif Nat.ble i 1507 then (bif Nat.ble i 1505 then (bif Nat.ble i 1504 then ⟨108,39,2,115,41,2⟩ else ⟨108,42,1,115,44,1⟩) else (bif Nat.ble i 1506 then ⟨108,42,2,115,44,2⟩ else ⟨211,39,5,218,41,5⟩)) else (bif Nat.ble i 1509 then (bif Nat.ble i 1508 then ⟨211,39,6,218,41,6⟩ else ⟨211,42,5,218,44,5⟩) else (bif Nat.ble i 1510 then ⟨211,42,6,218,44,6⟩ else ⟨219,39,5,226,41,5⟩))) else (bif Nat.ble i 1515 then (bif Nat.ble i 1513 then (bif Nat.ble i 1512 then ⟨219,39,6,226,41,6⟩ else ⟨219,42,5,226,44,5⟩) else (bif Nat.ble i 1514 then ⟨219,42,6,226,44,6⟩ else ⟨179,39,1,186,41,1⟩)) else (bif Nat.ble i 1517 then (bif Nat.ble i 1516 then ⟨179,39,2,186,41,2⟩ else ⟨179,42,1,186,44,1⟩) else (bif Nat.ble i 1518 then ⟨179,42,2,186,44,2⟩ else ⟨187,39,1,194,41,1⟩)))) else (bif Nat.ble i 1527 then (bif Nat.ble i 1523 then (bif Nat.ble i 1521 then (bif Nat.ble i 1520 then ⟨187,39,2,194,41,2⟩ else ⟨187,42,1,194,44,1⟩) else (bif Nat.ble i 1522 then ⟨187,42,2,194,44,2⟩ else ⟨71,36,1,77,36,1⟩)) else (bif Nat.ble i 1525 then (bif Nat.ble i 1524 then ⟨71,36,2,77,36,2⟩ else ⟨71,37,1,77,38,1⟩) else (bif Nat.ble i 1526 then ⟨71,37,2,77,38,2⟩ else ⟨78,36,1,85,36,1⟩))) else (bif Nat.ble i 1531 then (bif Nat.ble i 1529 then (bif Nat.ble i 1528 then ⟨78,36,2,85,36,2⟩ else ⟨78,37,1,85,38,1⟩) else (bif Nat.ble i 1530 then ⟨78,37,2,85,38,2⟩ else ⟨101,39,3,107,41,3⟩)) else (bif Nat.ble i 1533 then (bif Nat.ble i 1532 then ⟨101,39,4,107,41,4⟩ else ⟨101,42,3,107,44,3⟩) else (bif Nat.ble i 1534 then ⟨101,42,4,107,44,4⟩ else ⟨108,39,3,115,41,3⟩)))))

def boxes48 (i : Nat) : Bounds :=
  (bif Nat.ble i 1551 then (bif Nat.ble i 1543 then (bif Nat.ble i 1539 then (bif Nat.ble i 1537 then (bif Nat.ble i 1536 then ⟨108,39,4,115,41,4⟩ else ⟨108,42,3,115,44,3⟩) else (bif Nat.ble i 1538 then ⟨108,42,4,115,44,4⟩ else ⟨147,39,3,154,41,3⟩)) else (bif Nat.ble i 1541 then (bif Nat.ble i 1540 then ⟨147,39,4,154,41,4⟩ else ⟨147,42,3,154,44,3⟩) else (bif Nat.ble i 1542 then ⟨147,42,4,154,44,4⟩ else ⟨155,39,3,162,41,3⟩))) else (bif Nat.ble i 1547 then (bif Nat.ble i 1545 then (bif Nat.ble i 1544 then ⟨155,39,4,162,41,4⟩ else ⟨155,42,3,162,44,3⟩) else (bif Nat.ble i 1546 then ⟨155,42,4,162,44,4⟩ else ⟨198,54,1,204,54,1⟩)) else (bif Nat.ble i 1549 then (bif Nat.ble i 1548 then ⟨198,54,2,204,54,2⟩ else ⟨198,55,1,204,56,1⟩) else (bif Nat.ble i 1550 then ⟨198,55,2,204,56,2⟩ else ⟨205,54,1,212,54,1⟩)))) else (bif Nat.ble i 1559 then (bif Nat.ble i 1555 then (bif Nat.ble i 1553 then (bif Nat.ble i 1552 then ⟨205,54,2,212,54,2⟩ else ⟨205,55,1,212,56,1⟩) else (bif Nat.ble i 1554 then ⟨205,55,2,212,56,2⟩ else ⟨289,36,1,296,38,1⟩)) else (bif Nat.ble i 1557 then (bif Nat.ble i 1556 then ⟨289,36,2,296,38,3⟩ else ⟨289,39,1,296,41,1⟩) else (bif Nat.ble i 1558 then ⟨289,39,2,296,41,3⟩ else ⟨297,36,1,304,38,1⟩))) else (bif Nat.ble i 1563 then (bif Nat.ble i 1561 then (bif Nat.ble i 1560 then ⟨297,36,2,304,38,3⟩ else ⟨297,39,1,304,41,1⟩) else (bif Nat.ble i 1562 then ⟨297,39,2,304,41,3⟩ else ⟨138,50,1,144,51,2⟩)) else (bif Nat.ble i 1565 then (bif Nat.ble i 1564 then ⟨138,50,3,144,51,4⟩ else ⟨138,52,1,144,53,2⟩) else (bif Nat.ble i 1566 then ⟨138,52,3,144,53,4⟩ else ⟨145,50,1,152,51,2⟩)))))

def boxes49 (i : Nat) : Bounds :=
  (bif Nat.ble i 1583 then (bif Nat.ble i 1575 then (bif Nat.ble i 1571 then (bif Nat.ble i 1569 then (bif Nat.ble i 1568 then ⟨145,50,3,152,51,4⟩ else ⟨145,52,1,152,53,2⟩) else (bif Nat.ble i 1570 then ⟨145,52,3,152,53,4⟩ else ⟨153,54,1,159,54,2⟩)) else (bif Nat.ble i 1573 then (bif Nat.ble i 1572 then ⟨153,54,3,159,54,4⟩ else ⟨153,55,1,159,56,2⟩) else (bif Nat.ble i 1574 then ⟨153,55,3,159,56,4⟩ else ⟨160,54,1,167,54,2⟩))) else (bif Nat.ble i 1579 then (bif Nat.ble i 1577 then (bif Nat.ble i 1576 then ⟨160,54,3,167,54,4⟩ else ⟨160,55,1,167,56,2⟩) else (bif Nat.ble i 1578 then ⟨160,55,3,167,56,4⟩ else ⟨67,68,4,72,69,4⟩)) else (bif Nat.ble i 1581 then (bif Nat.ble i 1580 then ⟨67,68,5,72,69,6⟩ else ⟨67,70,4,72,72,4⟩) else (bif Nat.ble i 1582 then ⟨67,70,5,72,72,6⟩ else ⟨73,68,4,78,69,4⟩)))) else (bif Nat.ble i 1591 then (bif Nat.ble i 1587 then (bif Nat.ble i 1585 then (bif Nat.ble i 1584 then ⟨73,68,5,78,69,6⟩ else ⟨73,70,4,78,72,4⟩) else (bif Nat.ble i 1586 then ⟨79,68,1,85,69,1⟩ else ⟨79,68,2,85,69,3⟩)) else (bif Nat.ble i 1589 then (bif Nat.ble i 1588 then ⟨79,70,1,85,72,1⟩ else ⟨79,70,2,85,72,3⟩) else (bif Nat.ble i 1590 then ⟨86,68,1,93,69,1⟩ else ⟨86,70,1,93,72,1⟩))) else (bif Nat.ble i 1595 then (bif Nat.ble i 1593 then (bif Nat.ble i 1592 then ⟨33,68,1,43,69,1⟩ else ⟨33,68,2,43,69,3⟩) else (bif Nat.ble i 1594 then ⟨33,70,1,43,72,1⟩ else ⟨33,70,2,43,72,3⟩)) else (bif Nat.ble i 1597 then (bif Nat.ble i 1596 then ⟨44,68,1,54,69,1⟩ else ⟨44,68,2,54,69,3⟩) else (bif Nat.ble i 1598 then ⟨44,70,1,54,72,1⟩ else ⟨44,70,2,54,72,3⟩)))))

def boxes50 (i : Nat) : Bounds :=
  (bif Nat.ble i 1615 then (bif Nat.ble i 1607 then (bif Nat.ble i 1603 then (bif Nat.ble i 1601 then (bif Nat.ble i 1600 then ⟨131,33,3,138,35,3⟩ else ⟨131,33,4,138,35,4⟩) else (bif Nat.ble i 1602 then ⟨131,36,3,138,38,3⟩ else ⟨131,36,4,138,38,4⟩)) else (bif Nat.ble i 1605 then (bif Nat.ble i 1604 then ⟨139,33,3,146,35,3⟩ else ⟨139,33,4,146,35,4⟩) else (bif Nat.ble i 1606 then ⟨139,36,3,146,38,3⟩ else ⟨139,36,4,146,38,4⟩))) else (bif Nat.ble i 1611 then (bif Nat.ble i 1609 then (bif Nat.ble i 1608 then ⟨258,42,1,264,44,1⟩ else ⟨258,42,2,264,44,2⟩) else (bif Nat.ble i 1610 then ⟨258,45,1,264,47,1⟩ else ⟨258,45,2,264,47,2⟩)) else (bif Nat.ble i 1613 then (bif Nat.ble i 1612 then ⟨265,42,1,272,44,1⟩ else ⟨265,42,2,272,44,2⟩) else (bif Nat.ble i 1614 then ⟨265,45,1,272,47,1⟩ else ⟨265,45,2,272,47,2⟩)))) else (bif Nat.ble i 1623 then (bif Nat.ble i 1619 then (bif Nat.ble i 1617 then (bif Nat.ble i 1616 then ⟨60,73,5,72,75,5⟩ else ⟨60,73,6,72,75,6⟩) else (bif Nat.ble i 1618 then ⟨60,76,5,72,78,5⟩ else ⟨60,76,6,72,78,6⟩)) else (bif Nat.ble i 1621 then (bif Nat.ble i 1620 then ⟨73,73,5,85,75,5⟩ else ⟨73,73,6,85,75,6⟩) else (bif Nat.ble i 1622 then ⟨73,76,5,85,78,5⟩ else ⟨73,76,6,85,78,6⟩))) else (bif Nat.ble i 1627 then (bif Nat.ble i 1625 then (bif Nat.ble i 1624 then ⟨195,39,5,202,41,5⟩ else ⟨195,39,6,202,41,6⟩) else (bif Nat.ble i 1626 then ⟨195,42,5,202,44,5⟩ else ⟨195,42,6,202,44,6⟩)) else (bif Nat.ble i 1629 then (bif Nat.ble i 1628 then ⟨203,39,5,210,41,5⟩ else ⟨203,39,6,210,41,6⟩) else (bif Nat.ble i 1630 then ⟨203,42,5,210,44,5⟩ else ⟨203,42,6,210,44,6⟩)))))

def boxes51 (i : Nat) : Bounds :=
  (bif Nat.ble i 1647 then (bif Nat.ble i 1639 then (bif Nat.ble i 1635 then (bif Nat.ble i 1633 then (bif Nat.ble i 1632 then ⟨243,33,3,249,35,3⟩ else ⟨243,33,4,249,35,4⟩) else (bif Nat.ble i 1634 then ⟨243,36,3,249,38,3⟩ else ⟨243,36,4,249,38,4⟩)) else (bif Nat.ble i 1637 then (bif Nat.ble i 1636 then ⟨250,33,3,257,35,3⟩ else ⟨250,33,4,257,35,4⟩) else (bif Nat.ble i 1638 then ⟨101,33,1,107,35,1⟩ else ⟨101,33,2,107,35,2⟩))) else (bif Nat.ble i 1643 then (bif Nat.ble i 1641 then (bif Nat.ble i 1640 then ⟨101,36,1,107,38,1⟩ else ⟨101,36,2,107,38,2⟩) else (bif Nat.ble i 1642 then ⟨108,33,1,115,35,1⟩ else ⟨108,33,2,115,35,2⟩)) else (bif Nat.ble i 1645 then (bif Nat.ble i 1644 then ⟨108,36,1,115,38,1⟩ else ⟨108,36,2,115,38,2⟩) else (bif Nat.ble i 1646 then ⟨195,45,1,202,46,1⟩ else ⟨195,47,1,202,49,1⟩)))) else (bif Nat.ble i 1655 then (bif Nat.ble i 1651 then (bif Nat.ble i 1649 then (bif Nat.ble i 1648 then ⟨203,45,1,210,46,1⟩ else ⟨203,47,1,210,49,1⟩) else (bif Nat.ble i 1650 then ⟨94,56,1,100,58,1⟩ else ⟨94,56,2,100,58,3⟩)) else (bif Nat.ble i 1653 then (bif Nat.ble i 1652 then ⟨94,59,1,100,61,1⟩ else ⟨94,59,2,100,61,3⟩) else (bif Nat.ble i 1654 then ⟨101,56,1,108,58,1⟩ else ⟨101,56,2,108,58,3⟩))) else (bif Nat.ble i 1659 then (bif Nat.ble i 1657 then (bif Nat.ble i 1656 then ⟨101,59,1,108,61,1⟩ else ⟨101,59,2,108,61,3⟩) else (bif Nat.ble i 1658 then ⟨289,33,1,303,33,1⟩ else ⟨289,33,2,303,33,3⟩)) else (bif Nat.ble i 1661 then (bif Nat.ble i 1660 then ⟨289,34,1,303,35,1⟩ else ⟨289,34,2,303,35,3⟩) else (bif Nat.ble i 1662 then ⟨304,33,1,319,33,1⟩ else ⟨304,33,2,319,33,3⟩)))))

def boxes52 (i : Nat) : Bounds :=
  (bif Nat.ble i 1679 then (bif Nat.ble i 1671 then (bif Nat.ble i 1667 then (bif Nat.ble i 1665 then (bif Nat.ble i 1664 then ⟨304,34,1,319,35,1⟩ else ⟨304,34,2,319,35,3⟩) else (bif Nat.ble i 1666 then ⟨147,33,1,154,35,1⟩ else ⟨147,33,2,154,35,2⟩)) else (bif Nat.ble i 1669 then (bif Nat.ble i 1668 then ⟨147,36,1,154,38,1⟩ else ⟨147,36,2,154,38,2⟩) else (bif Nat.ble i 1670 then ⟨155,33,1,162,35,1⟩ else ⟨155,33,2,162,35,2⟩))) else (bif Nat.ble i 1675 then (bif Nat.ble i 1673 then (bif Nat.ble i 1672 then ⟨155,36,1,162,38,1⟩ else ⟨155,36,2,162,38,2⟩) else (bif Nat.ble i 1674 then ⟨155,64,1,162,65,1⟩ else ⟨155,64,2,162,65,2⟩)) else (bif Nat.ble i 1677 then (bif Nat.ble i 1676 then ⟨155,66,1,162,67,1⟩ else ⟨155,66,2,162,67,2⟩) else (bif Nat.ble i 1678 then ⟨163,64,1,171,65,1⟩ else ⟨163,64,2,171,65,2⟩)))) else (bif Nat.ble i 1687 then (bif Nat.ble i 1683 then (bif Nat.ble i 1681 then (bif Nat.ble i 1680 then ⟨163,66,1,171,67,1⟩ else ⟨163,66,2,171,67,2⟩) else (bif Nat.ble i 1682 then ⟨42,85,1,48,87,1⟩ else ⟨42,88,1,48,90,1⟩)) else (bif Nat.ble i 1685 then (bif Nat.ble i 1684 then ⟨42,88,2,48,90,2⟩ else ⟨49,85,1,55,87,1⟩) else (bif Nat.ble i 1686 then ⟨49,85,2,55,87,2⟩ else ⟨49,88,1,55,90,1⟩))) else (bif Nat.ble i 1691 then (bif Nat.ble i 1689 then (bif Nat.ble i 1688 then ⟨49,88,2,55,90,2⟩ else ⟨100,21,1,107,21,1⟩) else (bif Nat.ble i 1690 then ⟨100,21,2,107,21,2⟩ else ⟨100,22,1,107,23,1⟩)) else (bif Nat.ble i 1693 then (bif Nat.ble i 1692 then ⟨100,22,2,107,23,2⟩ else ⟨108,21,1,115,21,1⟩) else (bif Nat.ble i 1694 then ⟨108,21,2,115,21,2⟩ else ⟨108,22,1,115,23,1⟩)))))

def boxes53 (i : Nat) : Bounds :=
  (bif Nat.ble i 1711 then (bif Nat.ble i 1703 then (bif Nat.ble i 1699 then (bif Nat.ble i 1697 then (bif Nat.ble i 1696 then ⟨108,22,2,115,23,2⟩ else ⟨86,39,1,92,41,1⟩) else (bif Nat.ble i 1698 then ⟨86,39,2,92,41,2⟩ else ⟨86,42,1,92,44,1⟩)) else (bif Nat.ble i 1701 then (bif Nat.ble i 1700 then ⟨86,42,2,92,44,2⟩ else ⟨93,39,1,100,41,1⟩) else (bif Nat.ble i 1702 then ⟨93,39,2,100,41,2⟩ else ⟨93,42,1,100,44,1⟩))) else (bif Nat.ble i 1707 then (bif Nat.ble i 1705 then (bif Nat.ble i 1704 then ⟨93,42,2,100,44,2⟩ else ⟨227,45,4,234,46,4⟩) else (bif Nat.ble i 1706 then ⟨227,47,3,234,49,3⟩ else ⟨227,47,4,234,49,4⟩)) else (bif Nat.ble i 1709 then (bif Nat.ble i 1708 then ⟨235,45,3,242,46,3⟩ else ⟨235,45,4,242,46,4⟩) else (bif Nat.ble i 1710 then ⟨235,47,3,242,49,3⟩ else ⟨235,47,4,242,49,4⟩)))) else (bif Nat.ble i 1719 then (bif Nat.ble i 1715 then (bif Nat.ble i 1713 then (bif Nat.ble i 1712 then ⟨195,33,1,202,35,1⟩ else ⟨195,33,2,202,35,2⟩) else (bif Nat.ble i 1714 then ⟨195,36,1,202,38,1⟩ else ⟨195,36,2,202,38,2⟩)) else (bif Nat.ble i 1717 then (bif Nat.ble i 1716 then ⟨203,33,1,210,35,1⟩ else ⟨203,33,2,210,35,2⟩) else (bif Nat.ble i 1718 then ⟨203,36,1,210,38,1⟩ else ⟨203,36,2,210,38,2⟩))) else (bif Nat.ble i 1723 then (bif Nat.ble i 1721 then (bif Nat.ble i 1720 then ⟨79,50,1,85,52,1⟩ else ⟨79,50,2,85,52,3⟩) else (bif Nat.ble i 1722 then ⟨79,53,1,85,55,1⟩ else ⟨79,53,2,85,55,3⟩)) else (bif Nat.ble i 1725 then (bif Nat.ble i 1724 then ⟨86,50,1,93,52,1⟩ else ⟨86,50,2,93,52,3⟩) else (bif Nat.ble i 1726 then ⟨86,53,1,93,55,1⟩ else ⟨86,53,2,93,55,3⟩)))))

def boxes54 (i : Nat) : Bounds :=
  (bif Nat.ble i 1743 then (bif Nat.ble i 1735 then (bif Nat.ble i 1731 then (bif Nat.ble i 1729 then (bif Nat.ble i 1728 then ⟨168,54,3,174,54,4⟩ else ⟨168,55,1,174,56,2⟩) else (bif Nat.ble i 1730 then ⟨168,55,3,174,56,4⟩ else ⟨175,54,1,182,54,2⟩)) else (bif Nat.ble i 1733 then (bif Nat.ble i 1732 then ⟨175,54,3,182,54,4⟩ else ⟨175,55,1,182,56,2⟩) else (bif Nat.ble i 1734 then ⟨175,55,3,182,56,4⟩ else ⟨124,56,1,130,58,1⟩))) else (bif Nat.ble i 1739 then (bif Nat.ble i 1737 then (bif Nat.ble i 1736 then ⟨124,56,2,130,58,3⟩ else ⟨124,59,1,130,61,1⟩) else (bif Nat.ble i 1738 then ⟨124,59,2,130,61,3⟩ else ⟨131,56,1,137,58,1⟩)) else (bif Nat.ble i 1741 then (bif Nat.ble i 1740 then ⟨131,59,1,137,61,1⟩ else ⟨131,59,2,137,61,3⟩) else (bif Nat.ble i 1742 then ⟨258,36,1,265,38,1⟩ else ⟨258,36,2,265,38,3⟩)))) else (bif Nat.ble i 1751 then (bif Nat.ble i 1747 then (bif Nat.ble i 1745 then (bif Nat.ble i 1744 then ⟨258,39,1,265,41,1⟩ else ⟨258,39,2,265,41,3⟩) else (bif Nat.ble i 1746 then ⟨266,36,1,273,38,1⟩ else ⟨266,36,2,273,38,3⟩)) else (bif Nat.ble i 1749 then (bif Nat.ble i 1748 then ⟨266,39,1,273,41,1⟩ else ⟨266,39,2,273,41,3⟩) else (bif Nat.ble i 1750 then ⟨86,45,1,92,46,1⟩ else ⟨86,45,2,92,46,2⟩))) else (bif Nat.ble i 1755 then (bif Nat.ble i 1753 then (bif Nat.ble i 1752 then ⟨86,47,1,92,49,1⟩ else ⟨86,47,2,92,49,2⟩) else (bif Nat.ble i 1754 then ⟨93,45,1,100,46,1⟩ else ⟨93,45,2,100,46,2⟩)) else (bif Nat.ble i 1757 then (bif Nat.ble i 1756 then ⟨93,47,1,100,49,1⟩ else ⟨93,47,2,100,49,2⟩) else (bif Nat.ble i 1758 then ⟨163,27,1,170,29,1⟩ else ⟨163,27,2,170,29,2⟩)))))

def boxes55 (i : Nat) : Bounds :=
  (bif Nat.ble i 1775 then (bif Nat.ble i 1767 then (bif Nat.ble i 1763 then (bif Nat.ble i 1761 then (bif Nat.ble i 1760 then ⟨163,30,1,170,32,1⟩ else ⟨163,30,2,170,32,2⟩) else (bif Nat.ble i 1762 then ⟨171,27,1,178,29,1⟩ else ⟨171,27,2,178,29,2⟩)) else (bif Nat.ble i 1765 then (bif Nat.ble i 1764 then ⟨171,30,1,178,32,1⟩ else ⟨171,30,2,178,32,2⟩) else (bif Nat.ble i 1766 then ⟨116,39,1,122,41,1⟩ else ⟨116,39,2,122,41,2⟩))) else (bif Nat.ble i 1771 then (bif Nat.ble i 1769 then (bif Nat.ble i 1768 then ⟨116,42,1,122,44,1⟩ else ⟨116,42,2,122,44,2⟩) else (bif Nat.ble i 1770 then ⟨123,39,1,130,41,1⟩ else ⟨123,39,2,130,41,2⟩)) else (bif Nat.ble i 1773 then (bif Nat.ble i 1772 then ⟨123,42,1,130,44,1⟩ else ⟨123,42,2,130,44,2⟩) else (bif Nat.ble i 1774 then ⟨131,45,1,138,46,1⟩ else ⟨131,45,2,138,46,2⟩)))) else (bif Nat.ble i 1783 then (bif Nat.ble i 1779 then (bif Nat.ble i 1777 then (bif Nat.ble i 1776 then ⟨131,47,1,138,49,1⟩ else ⟨131,47,2,138,49,2⟩) else (bif Nat.ble i 1778 then ⟨139,45,1,146,46,1⟩ else ⟨139,45,2,146,46,2⟩)) else (bif Nat.ble i 1781 then (bif Nat.ble i 1780 then ⟨139,47,1,146,49,1⟩ else ⟨45,42,1,57,42,1⟩) else (bif Nat.ble i 1782 then ⟨45,42,2,57,42,2⟩ else ⟨45,43,1,57,44,1⟩))) else (bif Nat.ble i 1787 then (bif Nat.ble i 1785 then (bif Nat.ble i 1784 then ⟨45,43,2,57,44,2⟩ else ⟨58,42,1,70,42,1⟩) else (bif Nat.ble i 1786 then ⟨58,42,2,70,42,2⟩ else ⟨58,43,1,70,44,1⟩)) else (bif Nat.ble i 1789 then (bif Nat.ble i 1788 then ⟨58,43,2,70,44,2⟩ else ⟨274,36,5,280,38,6⟩) else (bif Nat.ble i 1790 then ⟨274,39,4,280,41,4⟩ else ⟨274,39,5,280,41,6⟩)))))

def boxes56 (i : Nat) : Bounds :=
  (bif Nat.ble i 1807 then (bif Nat.ble i 1799 then (bif Nat.ble i 1795 then (bif Nat.ble i 1793 then (bif Nat.ble i 1792 then ⟨281,36,4,288,38,4⟩ else ⟨281,36,5,288,38,6⟩) else (bif Nat.ble i 1794 then ⟨281,39,4,288,41,4⟩ else ⟨281,39,5,288,41,6⟩)) else (bif Nat.ble i 1797 then (bif Nat.ble i 1796 then ⟨100,24,1,107,24,1⟩ else ⟨100,24,2,107,24,2⟩) else (bif Nat.ble i 1798 then ⟨100,25,1,107,26,1⟩ else ⟨100,25,2,107,26,2⟩))) else (bif Nat.ble i 1803 then (bif Nat.ble i 1801 then (bif Nat.ble i 1800 then ⟨108,24,1,115,24,1⟩ else ⟨108,24,2,115,24,2⟩) else (bif Nat.ble i 1802 then ⟨108,25,1,115,26,1⟩ else ⟨108,25,2,115,26,2⟩)) else (bif Nat.ble i 1805 then (bif Nat.ble i 1804 then ⟨71,39,1,77,41,1⟩ else ⟨71,39,2,77,41,2⟩) else (bif Nat.ble i 1806 then ⟨71,42,1,77,44,1⟩ else ⟨71,42,2,77,44,2⟩)))) else (bif Nat.ble i 1815 then (bif Nat.ble i 1811 then (bif Nat.ble i 1809 then (bif Nat.ble i 1808 then ⟨78,39,1,85,41,1⟩ else ⟨78,39,2,85,41,2⟩) else (bif Nat.ble i 1810 then ⟨78,42,1,85,44,1⟩ else ⟨78,42,2,85,44,2⟩)) else (bif Nat.ble i 1813 then (bif Nat.ble i 1812 then ⟨100,9,1,107,11,2⟩ else ⟨100,9,3,107,11,4⟩) else (bif Nat.ble i 1814 then ⟨100,12,1,107,14,2⟩ else ⟨100,12,3,107,14,4⟩))) else (bif Nat.ble i 1819 then (bif Nat.ble i 1817 then (bif Nat.ble i 1816 then ⟨108,9,1,115,11,2⟩ else ⟨108,9,3,115,11,4⟩) else (bif Nat.ble i 1818 then ⟨108,12,1,115,14,2⟩ else ⟨108,12,3,115,14,4⟩)) else (bif Nat.ble i 1821 then (bif Nat.ble i 1820 then ⟨16,9,3,17,9,3⟩ else ⟨18,9,3,20,9,3⟩) else (bif Nat.ble i 1822 then ⟨45,18,1,48,18,1⟩ else ⟨45,18,2,48,18,2⟩)))))

def boxes57 (i : Nat) : Bounds :=
  (bif Nat.ble i 1839 then (bif Nat.ble i 1831 then (bif Nat.ble i 1827 then (bif Nat.ble i 1825 then (bif Nat.ble i 1824 then ⟨45,19,1,48,19,1⟩ else ⟨45,19,2,48,19,2⟩) else (bif Nat.ble i 1826 then ⟨49,18,1,52,18,1⟩ else ⟨49,18,2,52,18,2⟩)) else (bif Nat.ble i 1829 then (bif Nat.ble i 1828 then ⟨49,19,1,52,19,1⟩ else ⟨49,19,2,52,19,2⟩) else (bif Nat.ble i 1830 then ⟨26,7,2,30,7,2⟩ else ⟨31,7,2,35,7,2⟩))) else (bif Nat.ble i 1835 then (bif Nat.ble i 1833 then (bif Nat.ble i 1832 then ⟨28,10,3,31,10,3⟩ else ⟨28,11,3,31,12,3⟩) else (bif Nat.ble i 1834 then ⟨28,11,4,31,12,4⟩ else ⟨32,10,3,35,10,3⟩)) else (bif Nat.ble i 1837 then (bif Nat.ble i 1836 then ⟨32,11,3,35,12,3⟩ else ⟨32,11,4,35,12,4⟩) else (bif Nat.ble i 1838 then ⟨20,10,3,23,10,3⟩ else ⟨20,11,3,23,12,3⟩)))) else (bif Nat.ble i 1847 then (bif Nat.ble i 1843 then (bif Nat.ble i 1841 then (bif Nat.ble i 1840 then ⟨20,11,4,23,12,4⟩ else ⟨24,10,3,27,10,3⟩) else (bif Nat.ble i 1842 then ⟨24,11,3,27,12,3⟩ else ⟨24,11,4,27,12,4⟩)) else (bif Nat.ble i 1845 then (bif Nat.ble i 1844 then ⟨24,21,1,29,21,1⟩ else ⟨24,21,2,29,21,2⟩) else (bif Nat.ble i 1846 then ⟨24,22,1,29,23,1⟩ else ⟨24,22,2,29,23,2⟩))) else (bif Nat.ble i 1851 then (bif Nat.ble i 1849 then (bif Nat.ble i 1848 then ⟨30,21,1,36,21,1⟩ else ⟨30,21,2,36,21,2⟩) else (bif Nat.ble i 1850 then ⟨30,22,1,36,23,1⟩ else ⟨30,22,2,36,23,2⟩)) else (bif Nat.ble i 1853 then (bif Nat.ble i 1852 then ⟨21,15,5,28,15,5⟩ else ⟨21,16,5,28,17,5⟩) else (bif Nat.ble i 1854 then ⟨29,15,5,36,15,5⟩ else ⟨29,16,5,36,17,5⟩)))))

def boxes58 (i : Nat) : Bounds :=
  (bif Nat.ble i 1871 then (bif Nat.ble i 1863 then (bif Nat.ble i 1859 then (bif Nat.ble i 1857 then (bif Nat.ble i 1856 then ⟨8,21,5,14,23,5⟩ else ⟨8,21,6,14,23,6⟩) else (bif Nat.ble i 1858 then ⟨8,24,5,14,26,5⟩ else ⟨8,24,6,14,26,6⟩)) else (bif Nat.ble i 1861 then (bif Nat.ble i 1860 then ⟨15,21,5,21,23,5⟩ else ⟨15,21,6,21,23,6⟩) else (bif Nat.ble i 1862 then ⟨15,24,5,21,26,5⟩ else ⟨15,24,6,21,26,6⟩))) else (bif Nat.ble i 1867 then (bif Nat.ble i 1865 then (bif Nat.ble i 1864 then ⟨53,15,5,59,17,5⟩ else ⟨53,18,5,59,20,5⟩) else (bif Nat.ble i 1866 then ⟨53,18,6,59,20,6⟩ else ⟨60,15,5,67,17,5⟩)) else (bif Nat.ble i 1869 then (bif Nat.ble i 1868 then ⟨60,18,5,67,20,5⟩ else ⟨60,18,6,67,20,6⟩) else (bif Nat.ble i 1870 then ⟨22,18,3,28,18,3⟩ else ⟨22,18,4,28,18,4⟩)))) else (bif Nat.ble i 1879 then (bif Nat.ble i 1875 then (bif Nat.ble i 1873 then (bif Nat.ble i 1872 then ⟨22,19,3,28,20,3⟩ else ⟨22,19,4,28,20,4⟩) else (bif Nat.ble i 1874 then ⟨29,18,3,36,18,3⟩ else ⟨29,18,4,36,18,4⟩)) else (bif Nat.ble i 1877 then (bif Nat.ble i 1876 then ⟨29,19,3,36,20,3⟩ else ⟨29,19,4,36,20,4⟩) else (bif Nat.ble i 1878 then ⟨45,21,1,48,21,1⟩ else ⟨45,21,2,48,21,2⟩))) else (bif Nat.ble i 1883 then (bif Nat.ble i 1881 then (bif Nat.ble i 1880 then ⟨45,22,1,48,23,1⟩ else ⟨45,22,2,48,23,2⟩) else (bif Nat.ble i 1882 then ⟨49,21,1,52,21,1⟩ else ⟨49,21,2,52,21,2⟩)) else (bif Nat.ble i 1885 then (bif Nat.ble i 1884 then ⟨49,22,1,52,23,1⟩ else ⟨49,22,2,52,23,2⟩) else (bif Nat.ble i 1886 then ⟨36,9,1,43,11,1⟩ else ⟨36,9,2,43,11,2⟩)))))

def boxes59 (i : Nat) : Bounds :=
  (bif Nat.ble i 1903 then (bif Nat.ble i 1895 then (bif Nat.ble i 1891 then (bif Nat.ble i 1889 then (bif Nat.ble i 1888 then ⟨36,12,1,43,14,1⟩ else ⟨36,12,2,43,14,2⟩) else (bif Nat.ble i 1890 then ⟨44,9,1,51,11,1⟩ else ⟨44,9,2,51,11,2⟩)) else (bif Nat.ble i 1893 then (bif Nat.ble i 1892 then ⟨44,12,1,51,14,1⟩ else ⟨44,12,2,51,14,2⟩) else (bif Nat.ble i 1894 then ⟨21,8,1,22,8,1⟩ else ⟨21,9,1,22,9,1⟩))) else (bif Nat.ble i 1899 then (bif Nat.ble i 1897 then (bif Nat.ble i 1896 then ⟨23,8,1,25,8,1⟩ else ⟨23,9,1,25,9,1⟩) else (bif Nat.ble i 1898 then ⟨61,15,1,63,15,1⟩ else ⟨61,15,2,63,15,2⟩)) else (bif Nat.ble i 1901 then (bif Nat.ble i 1900 then ⟨61,16,1,63,17,1⟩ else ⟨61,16,2,63,17,2⟩) else (bif Nat.ble i 1902 then ⟨64,15,1,67,15,1⟩ else ⟨64,15,2,67,15,2⟩)))) else (bif Nat.ble i 1911 then (bif Nat.ble i 1907 then (bif Nat.ble i 1905 then (bif Nat.ble i 1904 then ⟨64,16,1,67,17,1⟩ else ⟨64,16,2,67,17,2⟩) else (bif Nat.ble i 1906 then ⟨37,15,3,44,15,3⟩ else ⟨37,15,4,44,15,4⟩)) else (bif Nat.ble i 1909 then (bif Nat.ble i 1908 then ⟨37,16,3,44,17,3⟩ else ⟨37,16,4,44,17,4⟩) else (bif Nat.ble i 1910 then ⟨45,15,3,52,15,3⟩ else ⟨45,15,4,52,15,4⟩))) else (bif Nat.ble i 1915 then (bif Nat.ble i 1913 then (bif Nat.ble i 1912 then ⟨45,16,3,52,17,3⟩ else ⟨45,16,4,52,17,4⟩) else (bif Nat.ble i 1914 then ⟨20,10,1,27,10,1⟩ else ⟨20,10,2,27,10,2⟩)) else (bif Nat.ble i 1917 then (bif Nat.ble i 1916 then ⟨20,11,1,27,12,1⟩ else ⟨20,11,2,27,12,2⟩) else (bif Nat.ble i 1918 then ⟨28,10,1,35,10,1⟩ else ⟨28,10,2,35,10,2⟩)))))

def boxes60 (i : Nat) : Bounds :=
  (bif Nat.ble i 1935 then (bif Nat.ble i 1927 then (bif Nat.ble i 1923 then (bif Nat.ble i 1921 then (bif Nat.ble i 1920 then ⟨28,11,1,35,12,1⟩ else ⟨28,11,2,35,12,2⟩) else (bif Nat.ble i 1922 then ⟨37,18,1,40,18,1⟩ else ⟨37,18,2,40,18,2⟩)) else (bif Nat.ble i 1925 then (bif Nat.ble i 1924 then ⟨37,19,1,40,20,1⟩ else ⟨37,19,2,40,20,2⟩) else (bif Nat.ble i 1926 then ⟨41,18,1,44,18,1⟩ else ⟨41,18,2,44,18,2⟩))) else (bif Nat.ble i 1931 then (bif Nat.ble i 1929 then (bif Nat.ble i 1928 then ⟨41,19,1,44,20,1⟩ else ⟨41,19,2,44,20,2⟩) else (bif Nat.ble i 1930 then ⟨13,10,1,15,10,1⟩ else ⟨13,10,2,15,10,2⟩)) else (bif Nat.ble i 1933 then (bif Nat.ble i 1932 then ⟨13,11,1,15,11,1⟩ else ⟨13,11,2,15,11,2⟩) else (bif Nat.ble i 1934 then ⟨16,10,1,19,10,1⟩ else ⟨16,10,2,19,10,2⟩)))) else (bif Nat.ble i 1943 then (bif Nat.ble i 1939 then (bif Nat.ble i 1937 then (bif Nat.ble i 1936 then ⟨16,11,1,19,11,1⟩ else ⟨16,11,2,19,11,2⟩) else (bif Nat.ble i 1938 then ⟨24,24,1,29,24,1⟩ else ⟨24,24,2,29,24,2⟩)) else (bif Nat.ble i 1941 then (bif Nat.ble i 1940 then ⟨24,25,1,29,26,1⟩ else ⟨24,25,2,29,26,2⟩) else (bif Nat.ble i 1942 then ⟨30,24,1,36,24,1⟩ else ⟨30,24,2,36,24,2⟩))) else (bif Nat.ble i 1947 then (bif Nat.ble i 1945 then (bif Nat.ble i 1944 then ⟨30,25,1,36,26,1⟩ else ⟨30,25,2,36,26,2⟩) else (bif Nat.ble i 1946 then ⟨227,42,2,230,42,2⟩ else ⟨227,43,2,230,44,2⟩)) else (bif Nat.ble i 1949 then (bif Nat.ble i 1948 then ⟨231,42,2,234,42,2⟩ else ⟨231,43,2,234,44,2⟩) else (bif Nat.ble i 1950 then ⟨235,39,2,238,39,2⟩ else ⟨235,40,2,238,41,2⟩)))))

def boxes61 (i : Nat) : Bounds :=
  (bif Nat.ble i 1967 then (bif Nat.ble i 1959 then (bif Nat.ble i 1955 then (bif Nat.ble i 1953 then (bif Nat.ble i 1952 then ⟨239,39,2,242,39,2⟩ else ⟨239,40,2,242,41,2⟩) else (bif Nat.ble i 1954 then ⟨183,54,1,185,54,1⟩ else ⟨183,54,2,185,54,2⟩)) else (bif Nat.ble i 1957 then (bif Nat.ble i 1956 then ⟨186,54,1,189,54,1⟩ else ⟨186,54,2,189,54,2⟩) else (bif Nat.ble i 1958 then ⟨203,42,2,206,42,2⟩ else ⟨203,43,2,206,44,2⟩))) else (bif Nat.ble i 1963 then (bif Nat.ble i 1961 then (bif Nat.ble i 1960 then ⟨207,42,2,210,42,2⟩ else ⟨207,43,2,210,44,2⟩) else (bif Nat.ble i 1962 then ⟨94,68,2,96,68,2⟩ else ⟨94,68,3,96,68,3⟩)) else (bif Nat.ble i 1965 then (bif Nat.ble i 1964 then ⟨94,69,2,96,69,2⟩ else ⟨94,69,3,96,69,3⟩) else (bif Nat.ble i 1966 then ⟨97,68,2,100,68,2⟩ else ⟨97,68,3,100,68,3⟩)))) else (bif Nat.ble i 1975 then (bif Nat.ble i 1971 then (bif Nat.ble i 1969 then (bif Nat.ble i 1968 then ⟨97,69,2,100,69,2⟩ else ⟨97,69,3,100,69,3⟩) else (bif Nat.ble i 1970 then ⟨94,70,2,96,70,2⟩ else ⟨94,70,3,96,70,3⟩)) else (bif Nat.ble i 1973 then (bif Nat.ble i 1972 then ⟨94,71,2,96,72,2⟩ else ⟨94,71,3,96,72,3⟩) else (bif Nat.ble i 1974 then ⟨97,70,2,100,70,2⟩ else ⟨97,70,3,100,70,3⟩))) else (bif Nat.ble i 1979 then (bif Nat.ble i 1977 then (bif Nat.ble i 1976 then ⟨97,71,2,100,72,2⟩ else ⟨97,71,3,100,72,3⟩) else (bif Nat.ble i 1978 then ⟨101,68,2,104,68,2⟩ else ⟨101,68,3,104,68,3⟩)) else (bif Nat.ble i 1981 then (bif Nat.ble i 1980 then ⟨101,69,2,104,69,2⟩ else ⟨101,69,3,104,69,3⟩) else (bif Nat.ble i 1982 then ⟨105,68,2,108,68,2⟩ else ⟨105,68,3,108,68,3⟩)))))

def boxes62 (i : Nat) : Bounds :=
  (bif Nat.ble i 1999 then (bif Nat.ble i 1991 then (bif Nat.ble i 1987 then (bif Nat.ble i 1985 then (bif Nat.ble i 1984 then ⟨105,69,2,108,69,2⟩ else ⟨105,69,3,108,69,3⟩) else (bif Nat.ble i 1986 then ⟨211,46,3,214,46,3⟩ else ⟨215,45,3,218,45,3⟩)) else (bif Nat.ble i 1989 then (bif Nat.ble i 1988 then ⟨215,46,3,218,46,3⟩ else ⟨94,65,2,96,65,2⟩) else (bif Nat.ble i 1990 then ⟨94,65,3,96,65,3⟩ else ⟨94,66,2,96,67,2⟩))) else (bif Nat.ble i 1995 then (bif Nat.ble i 1993 then (bif Nat.ble i 1992 then ⟨94,66,3,96,67,3⟩ else ⟨97,65,2,100,65,2⟩) else (bif Nat.ble i 1994 then ⟨97,65,3,100,65,3⟩ else ⟨97,66,2,100,67,2⟩)) else (bif Nat.ble i 1997 then (bif Nat.ble i 1996 then ⟨97,66,3,100,67,3⟩ else ⟨101,62,2,104,62,2⟩) else (bif Nat.ble i 1998 then ⟨101,62,3,104,62,3⟩ else ⟨101,63,2,104,64,2⟩)))) else (bif Nat.ble i 2007 then (bif Nat.ble i 2003 then (bif Nat.ble i 2001 then (bif Nat.ble i 2000 then ⟨101,63,3,104,64,3⟩ else ⟨105,62,2,108,62,2⟩) else (bif Nat.ble i 2002 then ⟨105,62,3,108,62,3⟩ else ⟨105,63,2,108,64,2⟩)) else (bif Nat.ble i 2005 then (bif Nat.ble i 2004 then ⟨101,65,2,104,65,2⟩ else ⟨101,65,3,104,65,3⟩) else (bif Nat.ble i 2006 then ⟨101,66,2,104,67,2⟩ else ⟨105,65,2,108,65,2⟩))) else (bif Nat.ble i 2011 then (bif Nat.ble i 2009 then (bif Nat.ble i 2008 then ⟨227,39,3,230,39,3⟩ else ⟨227,40,3,230,41,3⟩) else (bif Nat.ble i 2010 then ⟨231,39,3,234,39,3⟩ else ⟨231,40,3,234,41,3⟩)) else (bif Nat.ble i 2013 then (bif Nat.ble i 2012 then ⟨198,50,1,200,50,1⟩ else ⟨198,50,2,200,50,2⟩) else (bif Nat.ble i 2014 then ⟨198,51,1,200,51,1⟩ else ⟨198,51,2,200,51,2⟩)))))

def boxes63 (i : Nat) : Bounds :=
  (bif Nat.ble i 2031 then (bif Nat.ble i 2023 then (bif Nat.ble i 2019 then (bif Nat.ble i 2017 then (bif Nat.ble i 2016 then ⟨201,50,1,204,50,1⟩ else ⟨201,50,2,204,50,2⟩) else (bif Nat.ble i 2018 then ⟨201,51,1,204,51,1⟩ else ⟨201,51,2,204,51,2⟩)) else (bif Nat.ble i 2021 then (bif Nat.ble i 2020 then ⟨138,57,1,140,57,1⟩ else ⟨138,57,2,140,57,2⟩) else (bif Nat.ble i 2022 then ⟨138,58,1,140,58,1⟩ else ⟨138,58,2,140,58,2⟩))) else (bif Nat.ble i 2027 then (bif Nat.ble i 2025 then (bif Nat.ble i 2024 then ⟨141,57,1,144,57,1⟩ else ⟨141,57,2,144,57,2⟩) else (bif Nat.ble i 2026 then ⟨141,58,1,144,58,1⟩ else ⟨141,58,2,144,58,2⟩)) else (bif Nat.ble i 2029 then (bif Nat.ble i 2028 then ⟨227,46,2,230,46,2⟩ else ⟨231,46,2,234,46,2⟩) else (bif Nat.ble i 2030 then ⟨147,47,2,150,47,2⟩ else ⟨147,48,2,150,49,2⟩)))) else (bif Nat.ble i 2039 then (bif Nat.ble i 2035 then (bif Nat.ble i 2033 then (bif Nat.ble i 2032 then ⟨151,47,2,154,47,2⟩ else ⟨151,48,2,154,49,2⟩) else (bif Nat.ble i 2034 then ⟨155,47,2,158,47,2⟩ else ⟨155,48,2,158,49,2⟩)) else (bif Nat.ble i 2037 then (bif Nat.ble i 2036 then ⟨159,47,2,162,47,2⟩ else ⟨159,48,2,162,49,2⟩) else (bif Nat.ble i 2038 then ⟨243,39,5,245,39,5⟩ else ⟨243,40,5,245,41,5⟩))) else (bif Nat.ble i 2043 then (bif Nat.ble i 2041 then (bif Nat.ble i 2040 then ⟨246,39,5,249,39,5⟩ else ⟨246,40,5,249,41,5⟩) else (bif Nat.ble i 2042 then ⟨243,39,2,245,39,2⟩ else ⟨246,39,2,249,39,2⟩)) else (bif Nat.ble i 2045 then (bif Nat.ble i 2044 then ⟨250,39,2,253,39,2⟩ else ⟨250,40,2,253,41,2⟩) else (bif Nat.ble i 2046 then ⟨254,39,2,257,39,2⟩ else ⟨254,40,2,257,41,2⟩)))))

def boxes64 (i : Nat) : Bounds :=
  (bif Nat.ble i 2063 then (bif Nat.ble i 2055 then (bif Nat.ble i 2051 then (bif Nat.ble i 2049 then (bif Nat.ble i 2048 then ⟨171,47,2,174,47,2⟩ else ⟨171,48,2,174,49,2⟩) else (bif Nat.ble i 2050 then ⟨175,47,2,178,47,2⟩ else ⟨175,48,2,178,49,2⟩)) else (bif Nat.ble i 2053 then (bif Nat.ble i 2052 then ⟨211,42,2,214,42,2⟩ else ⟨215,42,2,218,42,2⟩) else (bif Nat.ble i 2054 then ⟨219,39,2,222,39,2⟩ else ⟨219,40,2,222,41,2⟩))) else (bif Nat.ble i 2059 then (bif Nat.ble i 2057 then (bif Nat.ble i 2056 then ⟨223,39,2,226,39,2⟩ else ⟨223,40,2,226,41,2⟩) else (bif Nat.ble i 2058 then ⟨227,39,5,230,39,5⟩ else ⟨227,40,5,230,41,5⟩)) else (bif Nat.ble i 2061 then (bif Nat.ble i 2060 then ⟨231,39,5,234,39,5⟩ else ⟨231,40,5,234,41,5⟩) else (bif Nat.ble i 2062 then ⟨168,50,1,170,50,1⟩ else ⟨168,50,2,170,50,2⟩)))) else (bif Nat.ble i 2071 then (bif Nat.ble i 2067 then (bif Nat.ble i 2065 then (bif Nat.ble i 2064 then ⟨168,51,1,170,51,1⟩ else ⟨168,51,2,170,51,2⟩) else (bif Nat.ble i 2066 then ⟨171,50,1,174,50,1⟩ else ⟨171,50,2,174,50,2⟩)) else (bif Nat.ble i 2069 then (bif Nat.ble i 2068 then ⟨171,51,1,174,51,1⟩ else ⟨171,51,2,174,51,2⟩) else (bif Nat.ble i 2070 then ⟨258,36,4,261,36,4⟩ else ⟨258,37,4,261,38,4⟩))) else (bif Nat.ble i 2075 then (bif Nat.ble i 2073 then (bif Nat.ble i 2072 then ⟨262,36,4,265,36,4⟩ else ⟨262,37,4,265,38,4⟩) else (bif Nat.ble i 2074 then ⟨44,79,3,49,79,3⟩ else ⟨44,80,3,49,81,3⟩)) else (bif Nat.ble i 2077 then (bif Nat.ble i 2076 then ⟨153,57,1,155,57,1⟩ else ⟨153,57,2,155,57,2⟩) else (bif Nat.ble i 2078 then ⟨153,58,1,155,58,1⟩ else ⟨153,58,2,155,58,2⟩)))))

def boxes65 (i : Nat) : Bounds :=
  (bif Nat.ble i 2095 then (bif Nat.ble i 2087 then (bif Nat.ble i 2083 then (bif Nat.ble i 2081 then (bif Nat.ble i 2080 then ⟨156,57,1,159,57,1⟩ else ⟨156,57,2,159,57,2⟩) else (bif Nat.ble i 2082 then ⟨156,58,1,159,58,1⟩ else ⟨156,58,2,159,58,2⟩)) else (bif Nat.ble i 2085 then (bif Nat.ble i 2084 then ⟨183,50,1,185,50,1⟩ else ⟨183,50,2,185,50,2⟩) else (bif Nat.ble i 2086 then ⟨183,51,1,185,51,1⟩ else ⟨183,51,2,185,51,2⟩))) else (bif Nat.ble i 2091 then (bif Nat.ble i 2089 then (bif Nat.ble i 2088 then ⟨186,50,1,189,50,1⟩ else ⟨186,50,2,189,50,2⟩) else (bif Nat.ble i 2090 then ⟨186,51,1,189,51,1⟩ else ⟨186,51,2,189,51,2⟩)) else (bif Nat.ble i 2093 then (bif Nat.ble i 2092 then ⟨171,42,2,174,42,2⟩ else ⟨171,43,2,174,44,2⟩) else (bif Nat.ble i 2094 then ⟨175,42,2,178,42,2⟩ else ⟨175,43,2,178,44,2⟩)))) else (bif Nat.ble i 2103 then (bif Nat.ble i 2099 then (bif Nat.ble i 2097 then (bif Nat.ble i 2096 then ⟨73,70,5,75,70,5⟩ else ⟨73,70,6,75,70,6⟩) else (bif Nat.ble i 2098 then ⟨73,71,5,75,72,5⟩ else ⟨73,71,6,75,72,6⟩)) else (bif Nat.ble i 2101 then (bif Nat.ble i 2100 then ⟨76,70,5,78,70,5⟩ else ⟨76,70,6,78,70,6⟩) else (bif Nat.ble i 2102 then ⟨76,71,5,78,72,5⟩ else ⟨76,71,6,78,72,6⟩))) else (bif Nat.ble i 2107 then (bif Nat.ble i 2105 then (bif Nat.ble i 2104 then ⟨86,68,2,89,68,2⟩ else ⟨86,68,3,89,68,3⟩) else (bif Nat.ble i 2106 then ⟨86,69,2,89,69,2⟩ else ⟨86,69,3,89,69,3⟩)) else (bif Nat.ble i 2109 then (bif Nat.ble i 2108 then ⟨90,68,2,93,68,2⟩ else ⟨90,68,3,93,68,3⟩) else (bif Nat.ble i 2110 then ⟨90,69,2,93,69,2⟩ else ⟨86,70,2,89,70,2⟩)))))

def boxes66 (i : Nat) : Bounds :=
  (bif Nat.ble i 2127 then (bif Nat.ble i 2119 then (bif Nat.ble i 2115 then (bif Nat.ble i 2113 then (bif Nat.ble i 2112 then ⟨86,70,3,89,70,3⟩ else ⟨86,71,2,89,72,2⟩) else (bif Nat.ble i 2114 then ⟨90,70,2,93,70,2⟩ else ⟨90,71,2,93,72,2⟩)) else (bif Nat.ble i 2117 then (bif Nat.ble i 2116 then ⟨250,36,3,253,36,3⟩ else ⟨250,37,3,253,38,3⟩) else (bif Nat.ble i 2118 then ⟨254,36,3,257,36,3⟩ else ⟨254,37,3,257,38,3⟩))) else (bif Nat.ble i 2123 then (bif Nat.ble i 2121 then (bif Nat.ble i 2120 then ⟨250,36,4,253,36,4⟩ else ⟨250,37,4,253,38,4⟩) else (bif Nat.ble i 2122 then ⟨254,36,4,257,36,4⟩ else ⟨254,37,4,257,38,4⟩)) else (bif Nat.ble i 2125 then (bif Nat.ble i 2124 then ⟨195,45,2,198,45,2⟩ else ⟨199,48,2,202,49,2⟩) else (bif Nat.ble i 2126 then ⟨203,48,2,206,49,2⟩ else ⟨207,47,2,210,47,2⟩)))) else (bif Nat.ble i 2135 then (bif Nat.ble i 2131 then (bif Nat.ble i 2129 then (bif Nat.ble i 2128 then ⟨207,48,2,210,49,2⟩ else ⟨42,85,2,44,85,2⟩) else (bif Nat.ble i 2130 then ⟨42,86,2,44,87,2⟩ else ⟨45,85,2,48,85,2⟩)) else (bif Nat.ble i 2133 then (bif Nat.ble i 2132 then ⟨45,86,2,48,87,2⟩ else ⟨227,46,3,230,46,3⟩) else (bif Nat.ble i 2134 then ⟨231,45,3,234,45,3⟩ else ⟨231,46,3,234,46,3⟩))) else (bif Nat.ble i 2139 then (bif Nat.ble i 2137 then (bif Nat.ble i 2136 then ⟨168,54,1,170,54,1⟩ else ⟨168,54,2,170,54,2⟩) else (bif Nat.ble i 2138 then ⟨171,54,1,174,54,1⟩ else ⟨171,54,2,174,54,2⟩)) else (bif Nat.ble i 2141 then (bif Nat.ble i 2140 then ⟨131,56,2,133,56,2⟩ else ⟨131,56,3,133,56,3⟩) else (bif Nat.ble i 2142 then ⟨131,57,2,133,58,2⟩ else ⟨131,57,3,133,58,3⟩)))))

def boxes67 (i : Nat) : Bounds :=
  (bif Nat.ble i 2159 then (bif Nat.ble i 2151 then (bif Nat.ble i 2147 then (bif Nat.ble i 2145 then (bif Nat.ble i 2144 then ⟨134,56,2,137,56,2⟩ else ⟨134,56,3,137,56,3⟩) else (bif Nat.ble i 2146 then ⟨134,57,2,137,58,2⟩ else ⟨134,57,3,137,58,3⟩)) else (bif Nat.ble i 2149 then (bif Nat.ble i 2148 then ⟨139,47,2,142,47,2⟩ else ⟨139,48,2,142,49,2⟩) else (bif Nat.ble i 2150 then ⟨143,47,2,146,47,2⟩ else ⟨143,48,2,146,49,2⟩))) else (bif Nat.ble i 2155 then (bif Nat.ble i 2153 then (bif Nat.ble i 2152 then ⟨274,36,4,276,36,4⟩ else ⟨274,37,4,276,38,4⟩) else (bif Nat.ble i 2154 then ⟨277,36,4,280,36,4⟩ else ⟨277,37,4,280,38,4⟩)) else (bif Nat.ble i 2157 then (bif Nat.ble i 2156 then ⟨213,45,3,214,45,3⟩ else ⟨105,63,3,106,63,3⟩) else (bif Nat.ble i 2158 then ⟨105,64,3,106,64,3⟩ else ⟨107,63,3,108,63,3⟩)))) else (bif Nat.ble i 2167 then (bif Nat.ble i 2163 then (bif Nat.ble i 2161 then (bif Nat.ble i 2160 then ⟨107,64,3,108,64,3⟩ else ⟨101,66,3,102,66,3⟩) else (bif Nat.ble i 2162 then ⟨101,67,3,102,67,3⟩ else ⟨103,66,3,104,66,3⟩)) else (bif Nat.ble i 2165 then (bif Nat.ble i 2164 then ⟨103,67,3,104,67,3⟩ else ⟨105,65,3,106,65,3⟩) else (bif Nat.ble i 2166 then ⟨105,66,2,106,66,2⟩ else ⟨105,67,2,106,67,2⟩))) else (bif Nat.ble i 2171 then (bif Nat.ble i 2169 then (bif Nat.ble i 2168 then ⟨107,66,2,108,66,2⟩ else ⟨107,67,2,108,67,2⟩) else (bif Nat.ble i 2170 then ⟨105,66,3,106,66,3⟩ else ⟨105,67,3,106,67,3⟩)) else (bif Nat.ble i 2173 then (bif Nat.ble i 2172 then ⟨107,66,3,108,66,3⟩ else ⟨107,67,3,108,67,3⟩) else (bif Nat.ble i 2174 then ⟨233,45,2,234,45,2⟩ else ⟨243,40,2,243,40,2⟩)))))

def boxes68 (i : Nat) : Bounds :=
  (bif Nat.ble i 2191 then (bif Nat.ble i 2183 then (bif Nat.ble i 2179 then (bif Nat.ble i 2177 then (bif Nat.ble i 2176 then ⟨243,41,2,243,41,2⟩ else ⟨244,40,2,245,40,2⟩) else (bif Nat.ble i 2178 then ⟨244,41,2,245,41,2⟩ else ⟨246,40,2,247,40,2⟩)) else (bif Nat.ble i 2181 then (bif Nat.ble i 2180 then ⟨246,41,2,247,41,2⟩ else ⟨248,40,2,249,40,2⟩) else (bif Nat.ble i 2182 then ⟨248,41,2,249,41,2⟩ else ⟨211,43,2,212,43,2⟩))) else (bif Nat.ble i 2187 then (bif Nat.ble i 2185 then (bif Nat.ble i 2184 then ⟨219,42,2,220,42,2⟩ else ⟨221,42,2,222,42,2⟩) else (bif Nat.ble i 2186 then ⟨223,44,2,224,44,2⟩ else ⟨225,44,2,226,44,2⟩)) else (bif Nat.ble i 2189 then (bif Nat.ble i 2188 then ⟨41,79,3,43,79,3⟩ else ⟨38,80,3,40,80,3⟩) else (bif Nat.ble i 2190 then ⟨38,81,3,40,81,3⟩ else ⟨41,80,3,43,80,3⟩)))) else (bif Nat.ble i 2199 then (bif Nat.ble i 2195 then (bif Nat.ble i 2193 then (bif Nat.ble i 2192 then ⟨41,81,3,43,81,3⟩ else ⟨90,69,3,91,69,3⟩) else (bif Nat.ble i 2194 then ⟨86,71,3,87,71,3⟩ else ⟨86,72,3,87,72,3⟩)) else (bif Nat.ble i 2197 then (bif Nat.ble i 2196 then ⟨88,71,3,89,71,3⟩ else ⟨88,72,3,89,72,3⟩) else (bif Nat.ble i 2198 then ⟨90,70,3,91,70,3⟩ else ⟨90,71,3,91,71,3⟩))) else (bif Nat.ble i 2203 then (bif Nat.ble i 2201 then (bif Nat.ble i 2200 then ⟨90,72,3,91,72,3⟩ else ⟨92,71,3,93,71,3⟩) else (bif Nat.ble i 2202 then ⟨92,72,3,93,72,3⟩ else ⟨199,45,2,200,45,2⟩)) else (bif Nat.ble i 2205 then (bif Nat.ble i 2204 then ⟨195,49,2,196,49,2⟩ else ⟨197,49,2,198,49,2⟩) else (bif Nat.ble i 2206 then ⟨209,46,2,210,46,2⟩ else ⟨205,47,2,206,47,2⟩)))))

def boxes69 (i : Nat) : Bounds :=
  (bif Nat.ble i 2223 then (bif Nat.ble i 2215 then (bif Nat.ble i 2211 then (bif Nat.ble i 2209 then (bif Nat.ble i 2208 then ⟨229,45,3,230,45,3⟩ else ⟨107,65,3,107,65,3⟩) else (bif Nat.ble i 2210 then ⟨108,65,3,108,65,3⟩ else ⟨232,45,2,232,45,2⟩)) else (bif Nat.ble i 2213 then (bif Nat.ble i 2212 then ⟨213,43,2,213,43,2⟩ else ⟨39,79,3,40,79,3⟩) else (bif Nat.ble i 2214 then ⟨92,69,3,92,69,3⟩ else ⟨93,69,3,93,69,3⟩))) else (bif Nat.ble i 2219 then (bif Nat.ble i 2217 then (bif Nat.ble i 2216 then ⟨92,70,3,92,70,3⟩ else ⟨201,45,2,201,45,2⟩) else (bif Nat.ble i 2218 then ⟨204,47,2,204,47,2⟩ else ⟨211,45,3,211,45,3⟩)) else (bif Nat.ble i 2221 then (bif Nat.ble i 2220 then ⟨212,45,3,212,45,3⟩ else ⟨227,45,2,227,45,2⟩) else (bif Nat.ble i 2222 then ⟨228,45,2,228,45,2⟩ else ⟨229,45,2,229,45,2⟩)))) else (bif Nat.ble i 2231 then (bif Nat.ble i 2227 then (bif Nat.ble i 2225 then (bif Nat.ble i 2224 then ⟨230,45,2,230,45,2⟩ else ⟨231,45,2,231,45,2⟩) else (bif Nat.ble i 2226 then ⟨211,44,2,211,44,2⟩ else ⟨212,44,2,212,44,2⟩)) else (bif Nat.ble i 2229 then (bif Nat.ble i 2228 then ⟨214,43,2,214,43,2⟩ else ⟨213,44,2,213,44,2⟩) else (bif Nat.ble i 2230 then ⟨214,44,2,214,44,2⟩ else ⟨215,43,2,215,43,2⟩))) else (bif Nat.ble i 2235 then (bif Nat.ble i 2233 then (bif Nat.ble i 2232 then ⟨216,43,2,216,43,2⟩ else ⟨215,44,2,215,44,2⟩) else (bif Nat.ble i 2234 then ⟨216,44,2,216,44,2⟩ else ⟨217,43,2,217,43,2⟩)) else (bif Nat.ble i 2237 then (bif Nat.ble i 2236 then ⟨218,43,2,218,43,2⟩ else ⟨217,44,2,217,44,2⟩) else (bif Nat.ble i 2238 then ⟨218,44,2,218,44,2⟩ else ⟨219,43,2,219,43,2⟩)))))

def boxes70 (i : Nat) : Bounds :=
  (bif Nat.ble i 2255 then (bif Nat.ble i 2247 then (bif Nat.ble i 2243 then (bif Nat.ble i 2241 then (bif Nat.ble i 2240 then ⟨220,43,2,220,43,2⟩ else ⟨219,44,2,219,44,2⟩) else (bif Nat.ble i 2242 then ⟨220,44,2,220,44,2⟩ else ⟨221,43,2,221,43,2⟩)) else (bif Nat.ble i 2245 then (bif Nat.ble i 2244 then ⟨222,43,2,222,43,2⟩ else ⟨221,44,2,221,44,2⟩) else (bif Nat.ble i 2246 then ⟨222,44,2,222,44,2⟩ else ⟨223,42,2,223,42,2⟩))) else (bif Nat.ble i 2251 then (bif Nat.ble i 2249 then (bif Nat.ble i 2248 then ⟨224,42,2,224,42,2⟩ else ⟨225,42,2,225,42,2⟩) else (bif Nat.ble i 2250 then ⟨226,42,2,226,42,2⟩ else ⟨223,43,2,223,43,2⟩)) else (bif Nat.ble i 2253 then (bif Nat.ble i 2252 then ⟨224,43,2,224,43,2⟩ else ⟨225,43,2,225,43,2⟩) else (bif Nat.ble i 2254 then ⟨226,43,2,226,43,2⟩ else ⟨38,79,3,38,79,3⟩)))) else (bif Nat.ble i 2263 then (bif Nat.ble i 2259 then (bif Nat.ble i 2257 then (bif Nat.ble i 2256 then ⟨93,70,3,93,70,3⟩ else ⟨195,46,2,195,46,2⟩) else (bif Nat.ble i 2258 then ⟨196,46,2,196,46,2⟩ else ⟨197,46,2,197,46,2⟩)) else (bif Nat.ble i 2261 then (bif Nat.ble i 2260 then ⟨198,46,2,198,46,2⟩ else ⟨202,45,2,202,45,2⟩) else (bif Nat.ble i 2262 then ⟨199,46,2,199,46,2⟩ else ⟨200,46,2,200,46,2⟩))) else (bif Nat.ble i 2267 then (bif Nat.ble i 2265 then (bif Nat.ble i 2264 then ⟨201,46,2,201,46,2⟩ else ⟨202,46,2,202,46,2⟩) else (bif Nat.ble i 2266 then ⟨195,47,2,195,47,2⟩ else ⟨196,47,2,196,47,2⟩)) else (bif Nat.ble i 2269 then (bif Nat.ble i 2268 then ⟨197,47,2,197,47,2⟩ else ⟨198,47,2,198,47,2⟩) else (bif Nat.ble i 2270 then ⟨195,48,2,195,48,2⟩ else ⟨196,48,2,196,48,2⟩)))))

def boxes71 (i : Nat) : Bounds :=
  (bif Nat.ble i 2282 then (bif Nat.ble i 2276 then (bif Nat.ble i 2273 then (bif Nat.ble i 2272 then ⟨197,48,2,197,48,2⟩ else ⟨198,48,2,198,48,2⟩) else (bif Nat.ble i 2274 then ⟨199,47,2,199,47,2⟩ else (bif Nat.ble i 2275 then ⟨200,47,2,200,47,2⟩ else ⟨201,47,2,201,47,2⟩))) else (bif Nat.ble i 2279 then (bif Nat.ble i 2277 then ⟨202,47,2,202,47,2⟩ else (bif Nat.ble i 2278 then ⟨203,45,2,203,45,2⟩ else ⟨204,45,2,204,45,2⟩)) else (bif Nat.ble i 2280 then ⟨205,45,2,205,45,2⟩ else (bif Nat.ble i 2281 then ⟨206,45,2,206,45,2⟩ else ⟨203,46,2,203,46,2⟩)))) else (bif Nat.ble i 2288 then (bif Nat.ble i 2285 then (bif Nat.ble i 2283 then ⟨204,46,2,204,46,2⟩ else (bif Nat.ble i 2284 then ⟨205,46,2,205,46,2⟩ else ⟨206,46,2,206,46,2⟩)) else (bif Nat.ble i 2286 then ⟨207,45,2,207,45,2⟩ else (bif Nat.ble i 2287 then ⟨208,45,2,208,45,2⟩ else ⟨209,45,2,209,45,2⟩))) else (bif Nat.ble i 2291 then (bif Nat.ble i 2289 then ⟨210,45,2,210,45,2⟩ else (bif Nat.ble i 2290 then ⟨207,46,2,207,46,2⟩ else ⟨208,46,2,208,46,2⟩)) else (bif Nat.ble i 2292 then ⟨203,47,2,203,47,2⟩ else (bif Nat.ble i 2293 then ⟨227,45,3,227,45,3⟩ else ⟨228,45,3,228,45,3⟩)))))

def leafBounds (i : Nat) : Bounds :=
  (bif Nat.ble i 1151 then (bif Nat.ble i 575 then (bif Nat.ble i 287 then (bif Nat.ble i 127 then (bif Nat.ble i 63 then (bif Nat.ble i 31 then boxes0 i else boxes1 i) else (bif Nat.ble i 95 then boxes2 i else boxes3 i)) else (bif Nat.ble i 191 then (bif Nat.ble i 159 then boxes4 i else boxes5 i) else (bif Nat.ble i 223 then boxes6 i else (bif Nat.ble i 255 then boxes7 i else boxes8 i)))) else (bif Nat.ble i 415 then (bif Nat.ble i 351 then (bif Nat.ble i 319 then boxes9 i else boxes10 i) else (bif Nat.ble i 383 then boxes11 i else boxes12 i)) else (bif Nat.ble i 479 then (bif Nat.ble i 447 then boxes13 i else boxes14 i) else (bif Nat.ble i 511 then boxes15 i else (bif Nat.ble i 543 then boxes16 i else boxes17 i))))) else (bif Nat.ble i 863 then (bif Nat.ble i 703 then (bif Nat.ble i 639 then (bif Nat.ble i 607 then boxes18 i else boxes19 i) else (bif Nat.ble i 671 then boxes20 i else boxes21 i)) else (bif Nat.ble i 767 then (bif Nat.ble i 735 then boxes22 i else boxes23 i) else (bif Nat.ble i 799 then boxes24 i else (bif Nat.ble i 831 then boxes25 i else boxes26 i)))) else (bif Nat.ble i 991 then (bif Nat.ble i 927 then (bif Nat.ble i 895 then boxes27 i else boxes28 i) else (bif Nat.ble i 959 then boxes29 i else boxes30 i)) else (bif Nat.ble i 1055 then (bif Nat.ble i 1023 then boxes31 i else boxes32 i) else (bif Nat.ble i 1087 then boxes33 i else (bif Nat.ble i 1119 then boxes34 i else boxes35 i)))))) else (bif Nat.ble i 1727 then (bif Nat.ble i 1439 then (bif Nat.ble i 1279 then (bif Nat.ble i 1215 then (bif Nat.ble i 1183 then boxes36 i else boxes37 i) else (bif Nat.ble i 1247 then boxes38 i else boxes39 i)) else (bif Nat.ble i 1343 then (bif Nat.ble i 1311 then boxes40 i else boxes41 i) else (bif Nat.ble i 1375 then boxes42 i else (bif Nat.ble i 1407 then boxes43 i else boxes44 i)))) else (bif Nat.ble i 1567 then (bif Nat.ble i 1503 then (bif Nat.ble i 1471 then boxes45 i else boxes46 i) else (bif Nat.ble i 1535 then boxes47 i else boxes48 i)) else (bif Nat.ble i 1631 then (bif Nat.ble i 1599 then boxes49 i else boxes50 i) else (bif Nat.ble i 1663 then boxes51 i else (bif Nat.ble i 1695 then boxes52 i else boxes53 i))))) else (bif Nat.ble i 2015 then (bif Nat.ble i 1855 then (bif Nat.ble i 1791 then (bif Nat.ble i 1759 then boxes54 i else boxes55 i) else (bif Nat.ble i 1823 then boxes56 i else boxes57 i)) else (bif Nat.ble i 1919 then (bif Nat.ble i 1887 then boxes58 i else boxes59 i) else (bif Nat.ble i 1951 then boxes60 i else (bif Nat.ble i 1983 then boxes61 i else boxes62 i)))) else (bif Nat.ble i 2143 then (bif Nat.ble i 2079 then (bif Nat.ble i 2047 then boxes63 i else boxes64 i) else (bif Nat.ble i 2111 then boxes65 i else boxes66 i)) else (bif Nat.ble i 2207 then (bif Nat.ble i 2175 then boxes67 i else boxes68 i) else (bif Nat.ble i 2239 then boxes69 i else (bif Nat.ble i 2271 then boxes70 i else boxes71 i)))))))

def row0 : List (Nat × Nat) := []

def row1 : List (Nat × Nat) := [(39,853),(43,687),(51,824),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(510,639)]

def row2 : List (Nat × Nat) := [(39,645),(43,687),(51,824),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(505,639)]

def row3 : List (Nat × Nat) := [(35,825),(43,815),(51,824),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(500,639)]

def row4 : List (Nat × Nat) := [(35,816),(51,843),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(495,639)]

def row5 : List (Nat × Nat) := [(35,738),(51,843),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(490,639)]

def row6 : List (Nat × Nat) := [(22,1894),(25,1896),(35,637),(51,843),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(485,639)]

def row7 : List (Nat × Nat) := [(20,768),(22,1895),(25,1897),(35,637),(43,1886),(51,1890),(67,911),(83,695),(99,869),(107,1812),(115,1816),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(480,639)]

def row8 : List (Nat × Nat) := [(8,805),(12,663),(15,1930),(19,1934),(27,1914),(35,1918),(43,1886),(51,1890),(67,911),(83,695),(99,869),(107,1812),(115,1816),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(475,639)]

def row9 : List (Nat × Nat) := [(8,748),(12,663),(15,1932),(19,1936),(27,1916),(35,1920),(43,1886),(51,1890),(67,911),(83,695),(99,869),(107,1812),(115,1816),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(470,639)]

def row10 : List (Nat × Nat) := [(12,757),(19,732),(27,1916),(35,1920),(43,1888),(51,1892),(67,911),(83,695),(99,869),(107,1814),(115,1818),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(465,639)]

def row11 : List (Nat × Nat) := [(19,878),(35,777),(43,1888),(51,1892),(67,911),(83,695),(99,869),(107,1814),(115,1818),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(460,639)]

def row12 : List (Nat × Nat) := [(19,878),(35,777),(43,1888),(51,1892),(67,911),(83,695),(99,869),(107,1814),(115,1818),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(455,639)]

def row13 : List (Nat × Nat) := [(21,829),(36,752),(52,882),(60,771),(63,1898),(67,1902),(75,684),(83,876),(99,651),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(321,842),(384,729),(447,840),(450,639)]

def row14 : List (Nat × Nat) := [(21,829),(36,752),(52,882),(60,771),(63,1900),(67,1904),(75,684),(83,876),(99,651),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(445,895)]

def row15 : List (Nat × Nat) := [(21,829),(36,752),(52,882),(60,771),(63,1900),(67,1904),(75,684),(83,876),(99,651),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(440,895)]

def row16 : List (Nat × Nat) := [(21,829),(36,692),(40,1922),(44,1926),(48,1822),(52,1826),(60,700),(67,657),(83,900),(99,810),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(435,895)]

def row17 : List (Nat × Nat) := [(21,829),(36,692),(40,1924),(44,1928),(48,1824),(52,1828),(60,700),(67,657),(83,900),(99,810),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(430,895)]

def row18 : List (Nat × Nat) := [(21,829),(36,692),(40,1924),(44,1928),(52,798),(60,641),(67,657),(83,900),(99,810),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(425,895)]

def row19 : List (Nat × Nat) := [(23,780),(29,1844),(36,1848),(44,781),(48,1878),(52,1882),(60,790),(67,898),(83,46),(91,182),(99,597),(107,1689),(115,1693),(130,548),(138,1282),(146,1286),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(420,895)]

def row20 : List (Nat × Nat) := [(23,780),(29,1846),(36,1850),(44,781),(48,1880),(52,1884),(60,790),(67,898),(83,46),(91,182),(99,597),(107,1691),(115,1695),(130,548),(138,1282),(146,1286),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(415,895)]

def row21 : List (Nat × Nat) := [(23,780),(29,1846),(36,1850),(44,708),(48,1880),(52,1884),(60,790),(67,898),(83,46),(91,182),(99,597),(107,1691),(115,1695),(130,548),(138,1282),(146,1286),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(410,879)]

def row22 : List (Nat × Nat) := [(23,780),(29,1938),(36,1942),(44,858),(52,650),(67,44),(75,121),(83,831),(91,0),(99,432),(107,1796),(115,1800),(130,370),(138,1284),(146,1288),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(405,879)]

def row23 : List (Nat × Nat) := [(23,780),(29,1940),(36,1944),(44,858),(52,650),(67,44),(75,121),(83,831),(91,0),(99,432),(107,1798),(115,1802),(130,370),(138,1284),(146,1288),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(400,879)]

def row24 : List (Nat × Nat) := [(23,780),(29,1940),(36,1944),(44,858),(52,650),(67,44),(75,79),(83,5),(91,544),(99,432),(107,1798),(115,1802),(130,370),(138,1284),(146,1288),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(395,879)]

def row25 : List (Nat × Nat) := [(26,915),(41,580),(56,433),(63,101),(70,881),(78,693),(85,318),(93,510),(100,64),(115,47),(122,1087),(130,1091),(138,1368),(146,1372),(162,407),(170,1758),(178,1762),(194,96),(210,636),(226,468),(242,196),(257,155),(289,409),(321,907),(384,237),(390,879)]

def row26 : List (Nat × Nat) := [(26,915),(41,580),(56,433),(63,101),(70,881),(78,693),(85,318),(93,510),(100,64),(115,47),(122,1087),(130,1091),(138,1368),(146,1372),(162,407),(170,1758),(178,1762),(194,96),(210,636),(226,468),(242,196),(257,155),(289,409),(321,907),(384,237),(385,879)]

def row27 : List (Nat × Nat) := [(26,915),(41,580),(56,433),(63,343),(70,605),(78,540),(85,404),(93,510),(100,64),(115,47),(122,1087),(130,1091),(138,1368),(146,1372),(162,407),(170,1758),(178,1762),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1321),(350,1325),(365,592),(380,331)]

def row28 : List (Nat × Nat) := [(26,817),(41,580),(49,223),(56,556),(63,27),(70,617),(78,596),(85,119),(100,599),(107,1438),(115,1442),(122,1089),(130,1093),(138,1370),(146,1374),(162,407),(170,1760),(178,1764),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1321),(350,1325),(365,592),(375,331)]

def row29 : List (Nat × Nat) := [(26,817),(41,580),(49,223),(56,556),(63,27),(70,617),(78,596),(85,119),(100,599),(107,1440),(115,1444),(122,1089),(130,1093),(138,1370),(146,1374),(162,407),(170,1760),(178,1764),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1323),(350,1327),(365,592),(370,331)]

def row30 : List (Nat × Nat) := [(26,817),(41,580),(49,223),(56,725),(63,292),(70,617),(78,596),(85,119),(100,599),(107,1440),(115,1444),(122,1089),(130,1093),(138,1370),(146,1374),(162,407),(170,1760),(178,1764),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1323),(350,1327),(365,592)]

def row31 : List (Nat × Nat) := [(41,165),(49,304),(56,66),(63,583),(70,227),(85,555),(92,1337),(100,1341),(107,1638),(115,1642),(122,1019),(130,1023),(138,1414),(146,1418),(154,1666),(162,1670),(170,1140),(178,1144),(186,1305),(194,1309),(202,1712),(210,1716),(226,238),(242,570),(257,97),(288,593),(303,1658),(319,1662),(335,69),(350,115),(360,592)]

def row32 : List (Nat × Nat) := [(41,165),(49,304),(56,66),(63,583),(70,227),(85,555),(92,1339),(100,1343),(107,1638),(115,1642),(122,1019),(130,1023),(138,1414),(146,1418),(154,1666),(162,1670),(170,1140),(178,1144),(186,1305),(194,1309),(202,1712),(210,1716),(226,238),(242,570),(257,97),(288,593),(303,1660),(319,1664),(335,69),(350,115),(355,592)]

def row33 : List (Nat × Nat) := [(41,165),(49,304),(56,66),(63,583),(70,227),(85,555),(92,1339),(100,1343),(107,1638),(115,1642),(122,1019),(130,1023),(138,1414),(146,1418),(154,1666),(162,1670),(170,1140),(178,1144),(186,1305),(194,1309),(202,1712),(210,1716),(226,238),(242,570),(257,97),(288,593),(303,1660),(319,1664),(335,69),(350,115)]

def row34 : List (Nat × Nat) := [(41,258),(56,384),(63,1027),(70,1031),(77,1523),(85,1527),(92,1193),(100,1197),(107,1640),(115,1644),(122,1021),(130,1025),(138,1416),(146,1420),(154,1668),(162,1672),(170,1142),(178,1146),(186,1307),(194,1311),(202,1714),(210,1718),(226,238),(242,570),(257,97),(265,1742),(273,1746),(280,930),(288,934),(296,1555),(304,1559),(319,144),(345,501)]

def row35 : List (Nat × Nat) := [(41,258),(56,384),(63,1029),(70,1033),(77,1525),(85,1529),(92,1195),(100,1199),(107,1640),(115,1644),(122,1021),(130,1025),(138,1416),(146,1420),(154,1668),(162,1672),(170,1142),(178,1146),(186,1307),(194,1311),(202,1714),(210,1718),(226,238),(242,570),(257,97),(265,1742),(273,1746),(280,930),(288,934),(296,1555),(304,1559),(319,144),(340,501)]

def row36 : List (Nat × Nat) := [(41,258),(56,384),(63,1029),(70,1033),(77,1525),(85,1529),(92,1195),(100,1199),(107,1640),(115,1644),(122,1021),(130,1025),(138,1416),(146,1420),(154,1668),(162,1672),(170,1142),(178,1146),(186,1307),(194,1311),(202,1714),(210,1718),(226,238),(242,570),(257,97),(265,1742),(273,1746),(280,930),(288,934),(296,1555),(304,1559),(319,144),(335,501)]

def row37 : List (Nat × Nat) := [(31,1058),(44,1062),(57,938),(70,942),(77,1804),(85,1808),(92,1697),(100,1701),(107,1499),(115,1503),(122,1766),(130,1770),(138,922),(146,926),(154,1469),(162,1473),(170,1492),(178,1496),(186,1515),(194,1519),(202,1007),(210,1011),(218,1269),(226,1272),(234,962),(242,965),(249,1224),(257,1227),(265,1744),(273,1748),(280,932),(288,936),(296,1557),(304,1561),(319,144),(330,154)]

def row38 : List (Nat × Nat) := [(31,1058),(44,1062),(57,940),(70,944),(77,1804),(85,1808),(92,1697),(100,1701),(107,1499),(115,1503),(122,1766),(130,1770),(138,922),(146,926),(154,1469),(162,1473),(170,1492),(178,1496),(186,1515),(194,1519),(202,1007),(210,1011),(218,1269),(226,1272),(234,962),(242,965),(249,1224),(257,1227),(265,1744),(273,1748),(280,932),(288,936),(296,1557),(304,1561),(319,144),(325,154)]

def row39 : List (Nat × Nat) := [(31,1058),(44,1062),(57,940),(70,944),(77,1804),(85,1808),(92,1697),(100,1701),(107,1499),(115,1503),(122,1766),(130,1770),(138,922),(146,926),(154,1469),(162,1473),(170,1492),(178,1496),(186,1515),(194,1519),(202,1007),(210,1011),(218,1269),(226,1272),(234,962),(242,965),(249,1224),(257,1227),(265,1744),(273,1748),(280,932),(288,936),(296,1557),(304,1561),(319,144),(320,154)]

def row40 : List (Nat × Nat) := [(31,1060),(44,1064),(57,1781),(70,1785),(77,1806),(85,1810),(92,1699),(100,1703),(107,1501),(115,1505),(122,1768),(130,1772),(138,924),(146,928),(154,1471),(162,1475),(170,1494),(178,1498),(186,1517),(194,1521),(202,1009),(210,1013),(218,1271),(226,1273),(234,964),(242,966),(249,1225),(257,1228),(264,1608),(272,1612),(286,418),(301,84),(315,277)]

def row41 : List (Nat × Nat) := [(31,1060),(44,1064),(57,1783),(70,1787),(77,1806),(85,1810),(92,1699),(100,1703),(107,1501),(115,1505),(122,1768),(130,1772),(138,924),(146,928),(154,1471),(162,1475),(170,1494),(178,1498),(186,1517),(194,1521),(202,1009),(210,1013),(218,1271),(226,1273),(234,964),(242,966),(249,1225),(257,1228),(264,1608),(272,1612),(286,418),(301,84),(310,277)]

def row42 : List (Nat × Nat) := [(31,1060),(44,1064),(57,1783),(70,1787),(77,1806),(85,1810),(92,1699),(100,1703),(107,1501),(115,1505),(122,1768),(130,1772),(138,924),(146,928),(154,1471),(162,1475),(170,1494),(178,1498),(186,1517),(194,1521),(202,1009),(210,1013),(218,1271),(226,1273),(234,964),(242,966),(249,1225),(257,1228),(264,1608),(272,1612),(286,418),(301,84),(305,277)]

def row43 : List (Nat × Nat) := [(44,527),(57,1274),(70,1278),(77,1446),(85,1450),(92,1750),(100,1754),(107,1185),(115,1189),(122,1201),(130,1205),(138,1774),(146,1778),(154,1163),(162,1166),(170,1254),(178,1258),(186,1261),(194,1265),(202,1646),(210,1648),(218,1110),(226,1114),(234,1156),(242,1159),(249,999),(257,1003),(264,1610),(272,1614),(286,418),(300,84)]

def row44 : List (Nat × Nat) := [(44,527),(57,1274),(70,1278),(77,1446),(85,1450),(92,1750),(100,1754),(107,1185),(115,1189),(122,1201),(130,1205),(138,1774),(146,1778),(154,1163),(162,1166),(170,1254),(178,1258),(186,1261),(194,1265),(202,1646),(210,1648),(218,1110),(226,1114),(234,1156),(242,1159),(249,999),(257,1003),(264,1610),(272,1614),(286,418),(295,84)]

def row45 : List (Nat × Nat) := [(44,527),(57,1276),(70,1280),(77,1448),(85,1452),(92,1752),(100,1756),(107,1187),(115,1191),(122,1203),(130,1207),(138,1776),(146,1780),(154,1165),(162,1168),(170,1256),(178,1260),(186,1263),(194,1267),(202,1647),(210,1649),(218,1112),(226,1116),(234,1157),(242,1161),(249,1001),(257,1005),(264,1610),(272,1614),(286,418),(290,84)]

def row46 : List (Nat × Nat) := [(44,527),(57,1276),(70,1280),(77,1448),(85,1452),(92,1752),(100,1756),(107,1187),(115,1191),(122,1203),(130,1207),(138,1776),(146,1780),(154,1165),(162,1168),(170,1256),(178,1260),(186,1263),(194,1267),(202,1647),(210,1649),(218,1112),(226,1116),(234,1157),(242,1161),(249,1001),(257,1005),(271,244),(285,423)]

def row47 : List (Nat × Nat) := [(44,527),(57,1276),(70,1280),(77,1448),(85,1452),(92,1752),(100,1756),(107,1187),(115,1191),(122,1203),(130,1207),(138,1776),(146,1780),(154,1165),(162,1168),(170,1256),(178,1260),(186,1263),(194,1267),(202,1647),(210,1649),(218,1112),(226,1116),(234,1157),(242,1161),(249,1001),(257,1005),(271,244),(280,423)]

def row48 : List (Nat × Nat) := [(37,546),(50,466),(57,1118),(64,1122),(71,1422),(78,1426),(85,1720),(93,1724),(108,456),(115,991),(123,995),(130,1246),(137,1250),(144,1563),(152,1567),(159,1376),(167,1380),(170,2062),(174,2066),(182,1356),(185,2084),(189,2088),(197,1480),(200,2012),(204,2016),(212,1129),(219,1360),(227,1364),(242,142),(257,98),(271,244),(275,423)]

def row49 : List (Nat × Nat) := [(37,546),(50,466),(57,1118),(64,1122),(71,1422),(78,1426),(85,1720),(93,1724),(108,456),(115,991),(123,995),(130,1246),(137,1250),(144,1563),(152,1567),(159,1376),(167,1380),(170,2064),(174,2068),(182,1356),(185,2086),(189,2090),(197,1480),(200,2014),(204,2018),(212,1129),(219,1360),(227,1364),(242,142),(257,98),(270,244)]

def row50 : List (Nat × Nat) := [(37,546),(50,466),(57,1118),(64,1122),(71,1422),(78,1426),(85,1720),(93,1724),(108,456),(115,991),(123,995),(130,1246),(137,1250),(144,1565),(152,1569),(159,1378),(167,1382),(174,1354),(182,1358),(189,1478),(197,1482),(204,1127),(212,1131),(219,1362),(227,1366),(242,142),(257,98),(265,244)]

def row51 : List (Nat × Nat) := [(37,546),(50,466),(57,1120),(64,1124),(71,1424),(78,1428),(85,1722),(93,1726),(108,456),(115,993),(123,997),(130,1248),(137,1252),(144,1565),(152,1569),(159,1378),(167,1382),(174,1354),(182,1358),(189,1478),(197,1482),(204,1127),(212,1131),(219,1362),(227,1366),(242,142),(257,98),(260,244)]

def row52 : List (Nat × Nat) := [(37,546),(50,466),(57,1120),(64,1124),(71,1424),(78,1428),(85,1722),(93,1726),(108,456),(115,993),(123,997),(130,1248),(137,1252),(144,1079),(152,1083),(159,1571),(167,1575),(170,2136),(174,2138),(182,1731),(185,1954),(189,1956),(197,987),(204,1547),(212,1551),(227,136),(255,474)]

def row53 : List (Nat × Nat) := [(37,546),(50,466),(57,1120),(64,1124),(71,1424),(78,1428),(85,1722),(93,1726),(108,456),(115,993),(123,997),(130,1248),(137,1252),(144,1081),(152,1085),(159,1573),(167,1577),(174,1729),(182,1733),(189,985),(197,989),(204,1549),(212,1553),(227,136),(250,474)]

def row54 : List (Nat × Nat) := [(50,111),(57,1169),(64,1173),(71,1313),(78,1317),(93,420),(100,1650),(108,1654),(115,1216),(123,1220),(130,1735),(137,1739),(144,1081),(152,1085),(159,1573),(167,1577),(174,1729),(182,1733),(189,985),(197,989),(204,1549),(212,1553),(227,136),(245,474)]

def row55 : List (Nat × Nat) := [(50,111),(57,1169),(64,1173),(71,1313),(78,1317),(93,420),(100,1650),(108,1654),(115,1216),(123,1220),(130,1735),(137,1739),(140,2020),(144,2024),(152,1136),(155,2076),(159,2080),(167,1457),(174,1148),(182,1152),(189,1238),(197,1242),(219,314),(240,76)]

def row56 : List (Nat × Nat) := [(50,111),(57,1169),(64,1173),(71,1313),(78,1317),(93,420),(100,1650),(108,1654),(115,1216),(123,1220),(130,1735),(137,1739),(140,2022),(144,2026),(152,1136),(155,2078),(159,2082),(167,1457),(174,1148),(182,1152),(189,1238),(197,1242),(219,314),(235,76)]

def row57 : List (Nat × Nat) := [(38,968),(50,972),(57,1171),(64,1175),(71,1315),(78,1319),(93,420),(100,1652),(108,1656),(115,1218),(123,1222),(130,1737),(137,1740),(144,1134),(152,1138),(159,1455),(167,1459),(174,1150),(182,1154),(189,1240),(197,1244),(219,314),(230,76)]

def row58 : List (Nat × Nat) := [(38,970),(50,974),(57,1171),(64,1175),(71,1315),(78,1319),(93,420),(100,1652),(108,1656),(115,1218),(123,1222),(130,1737),(137,1740),(144,1134),(152,1138),(159,1455),(167,1459),(174,1150),(182,1154),(189,1240),(197,1244),(219,314),(225,76)]

def row59 : List (Nat × Nat) := [(38,970),(50,974),(57,1171),(64,1175),(71,1315),(78,1319),(93,420),(100,1652),(108,1656),(115,1218),(123,1222),(130,1737),(137,1740),(152,619),(167,22),(182,536),(197,57),(219,574),(220,76)]

def row60 : List (Nat × Nat) := [(53,295),(65,1177),(78,1181),(85,976),(93,980),(100,1066),(108,1069),(115,954),(123,958),(130,1071),(137,1075),(152,619),(167,22),(182,536),(197,57),(215,574)]

def row61 : List (Nat × Nat) := [(53,295),(65,1179),(78,1183),(85,976),(93,980),(100,1066),(108,1069),(115,954),(123,958),(130,1071),(137,1075),(152,619),(167,22),(182,536),(197,57),(210,574)]

def row62 : List (Nat × Nat) := [(53,295),(65,1179),(78,1183),(85,976),(93,980),(100,1066),(108,1069),(115,954),(123,958),(130,1071),(137,1075),(145,1406),(154,1410),(162,1674),(171,1678),(188,163),(205,603)]

def row63 : List (Nat × Nat) := [(53,310),(78,18),(85,978),(93,982),(100,1068),(108,1070),(115,956),(123,960),(130,1073),(137,1077),(145,1406),(154,1410),(162,1674),(171,1678),(188,163),(200,603)]

def row64 : List (Nat × Nat) := [(53,310),(78,18),(85,978),(93,982),(100,1068),(108,1070),(115,956),(123,960),(130,1073),(137,1077),(145,1408),(154,1412),(162,1676),(171,1680),(188,163),(195,603)]

def row65 : List (Nat × Nat) := [(53,310),(78,18),(85,978),(93,982),(100,1068),(108,1070),(115,956),(123,960),(130,1073),(137,1077),(145,1408),(154,1412),(162,1676),(171,1680),(188,163),(190,603)]

def row66 : List (Nat × Nat) := [(43,1592),(54,1596),(66,530),(78,333),(85,1586),(93,1590),(100,1014),(108,1016),(115,1484),(123,1488),(137,99),(154,296),(171,177),(185,560)]

def row67 : List (Nat × Nat) := [(43,1592),(54,1596),(66,530),(78,333),(85,1586),(93,1590),(100,1014),(108,1016),(115,1484),(123,1488),(137,99),(154,296),(171,177),(180,560)]

def row68 : List (Nat × Nat) := [(43,1594),(54,1598),(66,530),(78,333),(85,1588),(93,1591),(100,1015),(108,1017),(115,1486),(123,1490),(137,99),(154,296),(171,177),(175,560)]

def row69 : List (Nat × Nat) := [(43,1594),(54,1598),(66,530),(78,333),(85,1588),(93,1591),(100,1015),(108,1017),(115,1486),(123,1490),(137,99),(154,157),(170,267)]

def row70 : List (Nat × Nat) := [(43,1594),(54,1598),(66,530),(78,333),(85,1588),(93,1591),(100,1015),(108,1017),(115,1486),(123,1490),(137,99),(154,157),(165,267)]

def row71 : List (Nat × Nat) := [(60,572),(85,198),(98,1430),(111,1434),(137,380),(154,157),(160,267)]

def row72 : List (Nat × Nat) := [(60,572),(85,198),(98,1430),(111,1434),(137,380),(154,157),(155,267)]

def row73 : List (Nat × Nat) := [(60,572),(85,198),(98,1430),(111,1434),(137,380),(150,325)]

def row74 : List (Nat × Nat) := [(60,572),(85,198),(98,1432),(111,1436),(137,380),(145,325)]

def row75 : List (Nat × Nat) := [(60,572),(85,198),(98,1432),(111,1436),(137,380),(140,325)]

def row76 : List (Nat × Nat) := [(60,572),(85,198),(98,1432),(111,1436),(135,380)]

def row77 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(130,578)]

def row78 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(125,578)]

def row79 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(120,578)]

def row80 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(115,578)]

def row81 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(110,578)]

def row82 : List (Nat × Nat) := [(61,135),(85,508),(105,561)]

def row83 : List (Nat × Nat) := [(48,1682),(55,1685),(69,156),(85,65),(100,40)]

def row84 : List (Nat × Nat) := [(48,1682),(55,1685),(69,156),(85,65),(95,40)]

def row85 : List (Nat × Nat) := [(48,1682),(55,1685),(69,156),(85,65),(90,40)]

def row86 : List (Nat × Nat) := [(48,1683),(55,1687),(69,156),(85,65)]

def row87 : List (Nat × Nat) := [(48,1683),(55,1687),(69,156),(80,75)]

def row88 : List (Nat × Nat) := [(48,1683),(55,1687),(69,156),(75,75)]

def row89 : List (Nat × Nat) := [(56,476),(69,356),(70,75)]

def row90 : List (Nat × Nat) := [(56,476),(65,356)]

def row91 : List (Nat × Nat) := [(56,476),(60,356)]

def row92 : List (Nat × Nat) := [(55,476)]

def row93 : List (Nat × Nat) := [(50,476)]

def rowsT1 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 52 then (bif Nat.ble j 25 then (bif Nat.ble j 12 then (bif Nat.ble j 5 then (bif Nat.ble j 2 then (bif Nat.ble j 0 then row0 else (bif Nat.ble j 1 then row0 else row0)) else (bif Nat.ble j 3 then row1 else (bif Nat.ble j 4 then row2 else row3))) else (bif Nat.ble j 8 then (bif Nat.ble j 6 then row4 else (bif Nat.ble j 7 then row5 else row6)) else (bif Nat.ble j 10 then (bif Nat.ble j 9 then row7 else row8) else (bif Nat.ble j 11 then row9 else row10)))) else (bif Nat.ble j 18 then (bif Nat.ble j 15 then (bif Nat.ble j 13 then row11 else (bif Nat.ble j 14 then row12 else row13)) else (bif Nat.ble j 16 then row14 else (bif Nat.ble j 17 then row15 else row16))) else (bif Nat.ble j 21 then (bif Nat.ble j 19 then row17 else (bif Nat.ble j 20 then row18 else row19)) else (bif Nat.ble j 23 then (bif Nat.ble j 22 then row20 else row21) else (bif Nat.ble j 24 then row22 else row23))))) else (bif Nat.ble j 38 then (bif Nat.ble j 31 then (bif Nat.ble j 28 then (bif Nat.ble j 26 then row24 else (bif Nat.ble j 27 then row25 else row26)) else (bif Nat.ble j 29 then row27 else (bif Nat.ble j 30 then row28 else row29))) else (bif Nat.ble j 34 then (bif Nat.ble j 32 then row30 else (bif Nat.ble j 33 then row31 else row32)) else (bif Nat.ble j 36 then (bif Nat.ble j 35 then row33 else row34) else (bif Nat.ble j 37 then row35 else row36)))) else (bif Nat.ble j 45 then (bif Nat.ble j 41 then (bif Nat.ble j 39 then row37 else (bif Nat.ble j 40 then row38 else row39)) else (bif Nat.ble j 43 then (bif Nat.ble j 42 then row40 else row41) else (bif Nat.ble j 44 then row42 else row43))) else (bif Nat.ble j 48 then (bif Nat.ble j 46 then row44 else (bif Nat.ble j 47 then row45 else row46)) else (bif Nat.ble j 50 then (bif Nat.ble j 49 then row47 else row48) else (bif Nat.ble j 51 then row49 else row50)))))) else (bif Nat.ble j 78 then (bif Nat.ble j 65 then (bif Nat.ble j 58 then (bif Nat.ble j 55 then (bif Nat.ble j 53 then row51 else (bif Nat.ble j 54 then row52 else row53)) else (bif Nat.ble j 56 then row54 else (bif Nat.ble j 57 then row55 else row56))) else (bif Nat.ble j 61 then (bif Nat.ble j 59 then row57 else (bif Nat.ble j 60 then row58 else row59)) else (bif Nat.ble j 63 then (bif Nat.ble j 62 then row60 else row61) else (bif Nat.ble j 64 then row62 else row63)))) else (bif Nat.ble j 71 then (bif Nat.ble j 68 then (bif Nat.ble j 66 then row64 else (bif Nat.ble j 67 then row65 else row66)) else (bif Nat.ble j 69 then row67 else (bif Nat.ble j 70 then row68 else row69))) else (bif Nat.ble j 74 then (bif Nat.ble j 72 then row70 else (bif Nat.ble j 73 then row71 else row72)) else (bif Nat.ble j 76 then (bif Nat.ble j 75 then row73 else row74) else (bif Nat.ble j 77 then row75 else row76))))) else (bif Nat.ble j 91 then (bif Nat.ble j 84 then (bif Nat.ble j 81 then (bif Nat.ble j 79 then row77 else (bif Nat.ble j 80 then row78 else row79)) else (bif Nat.ble j 82 then row80 else (bif Nat.ble j 83 then row81 else row82))) else (bif Nat.ble j 87 then (bif Nat.ble j 85 then row83 else (bif Nat.ble j 86 then row84 else row85)) else (bif Nat.ble j 89 then (bif Nat.ble j 88 then row86 else row87) else (bif Nat.ble j 90 then row88 else row89)))) else (bif Nat.ble j 98 then (bif Nat.ble j 94 then (bif Nat.ble j 92 then row90 else (bif Nat.ble j 93 then row91 else row92)) else (bif Nat.ble j 96 then (bif Nat.ble j 95 then row93 else row0) else (bif Nat.ble j 97 then row0 else row0))) else (bif Nat.ble j 101 then (bif Nat.ble j 99 then row0 else (bif Nat.ble j 100 then row0 else row0)) else (bif Nat.ble j 103 then (bif Nat.ble j 102 then row0 else row0) else (bif Nat.ble j 104 then row0 else row0)))))))

def row94 : List (Nat × Nat) := [(35,662),(51,843),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(486,639)]

def row95 : List (Nat × Nat) := [(30,1830),(35,1831),(51,843),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(481,639)]

def row96 : List (Nat × Nat) := [(25,914),(35,637),(51,843),(67,814),(99,660),(130,774),(162,803),(194,776),(257,753),(321,842),(384,729),(447,840),(476,639)]

def row97 : List (Nat × Nat) := [(20,723),(25,914),(35,637),(43,1887),(51,1891),(67,911),(83,695),(99,869),(107,1812),(115,1816),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(471,639)]

def row98 : List (Nat × Nat) := [(8,854),(12,688),(15,1931),(19,1935),(27,1915),(35,1919),(43,1887),(51,1891),(67,911),(83,695),(99,869),(107,1812),(115,1816),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(466,639)]

def row99 : List (Nat × Nat) := [(8,646),(12,688),(15,1933),(19,1937),(27,1917),(35,1921),(43,1887),(51,1891),(67,911),(83,695),(99,869),(107,1812),(115,1816),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(461,639)]

def row100 : List (Nat × Nat) := [(12,757),(19,732),(27,1917),(35,1921),(43,1889),(51,1893),(67,911),(83,695),(99,869),(107,1814),(115,1818),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(456,639)]

def row101 : List (Nat × Nat) := [(19,878),(35,777),(43,1889),(51,1893),(67,911),(83,695),(99,869),(107,1814),(115,1818),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(451,639)]

def row102 : List (Nat × Nat) := [(19,878),(35,777),(43,1889),(51,1893),(67,911),(83,695),(99,869),(107,1814),(115,1818),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(446,840)]

def row103 : List (Nat × Nat) := [(21,829),(36,752),(52,882),(60,771),(63,1899),(67,1903),(75,684),(83,876),(99,651),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(321,842),(384,729),(441,840)]

def row104 : List (Nat × Nat) := [(21,829),(36,752),(52,882),(60,771),(63,1901),(67,1905),(75,684),(83,876),(99,651),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(436,895)]

def row105 : List (Nat × Nat) := [(21,829),(36,752),(52,882),(60,771),(63,1901),(67,1905),(75,684),(83,876),(99,651),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(431,895)]

def row106 : List (Nat × Nat) := [(21,829),(36,692),(40,1923),(44,1927),(48,1823),(52,1827),(60,700),(67,657),(83,900),(99,810),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(426,895)]

def row107 : List (Nat × Nat) := [(21,829),(36,692),(40,1925),(44,1929),(48,1825),(52,1829),(60,700),(67,657),(83,900),(99,810),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(421,895)]

def row108 : List (Nat × Nat) := [(21,829),(36,692),(40,1925),(44,1929),(52,798),(60,641),(67,657),(83,900),(99,810),(115,607),(130,62),(146,441),(162,802),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(416,895)]

def row109 : List (Nat × Nat) := [(23,780),(29,1845),(36,1849),(44,781),(48,1879),(52,1883),(60,790),(67,898),(83,46),(91,182),(99,597),(107,1690),(115,1694),(130,548),(138,1283),(146,1287),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(411,895)]

def row110 : List (Nat × Nat) := [(23,780),(29,1847),(36,1851),(44,781),(48,1881),(52,1885),(60,790),(67,898),(83,46),(91,182),(99,597),(107,1692),(115,1696),(130,548),(138,1283),(146,1287),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(406,895)]

def row111 : List (Nat × Nat) := [(23,780),(29,1847),(36,1851),(44,708),(48,1881),(52,1885),(60,790),(67,898),(83,46),(91,182),(99,597),(107,1692),(115,1696),(130,548),(138,1283),(146,1287),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(401,879)]

def row112 : List (Nat × Nat) := [(23,780),(29,1939),(36,1943),(44,858),(52,650),(67,44),(75,121),(83,268),(91,0),(99,432),(107,1797),(115,1801),(130,370),(138,1285),(146,1289),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(396,879)]

def row113 : List (Nat × Nat) := [(23,780),(29,1941),(36,1945),(44,858),(52,650),(67,44),(75,121),(83,268),(91,0),(99,432),(107,1799),(115,1803),(130,370),(138,1285),(146,1289),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(391,879)]

def row114 : List (Nat × Nat) := [(23,780),(29,1941),(36,1945),(44,858),(52,650),(67,44),(75,79),(83,5),(91,544),(99,432),(107,1799),(115,1803),(130,370),(138,1285),(146,1289),(162,197),(178,571),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(386,879)]

def row115 : List (Nat × Nat) := [(26,915),(41,580),(56,433),(63,101),(70,323),(78,461),(85,318),(93,510),(100,64),(115,47),(122,1088),(130,1092),(138,1369),(146,1373),(162,407),(170,1759),(178,1763),(194,96),(210,636),(226,468),(242,196),(257,155),(289,409),(321,907),(381,237)]

def row116 : List (Nat × Nat) := [(26,915),(41,580),(56,433),(63,101),(70,323),(78,461),(85,318),(93,510),(100,64),(115,47),(122,1088),(130,1092),(138,1369),(146,1373),(162,407),(170,1759),(178,1763),(194,96),(210,636),(226,468),(242,196),(257,155),(289,409),(321,907),(376,237)]

def row117 : List (Nat × Nat) := [(26,915),(41,580),(56,433),(63,343),(70,605),(78,540),(85,404),(93,510),(100,64),(115,47),(122,1088),(130,1092),(138,1369),(146,1373),(162,407),(170,1759),(178,1763),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1321),(350,1325),(365,592),(371,331)]

def row118 : List (Nat × Nat) := [(26,817),(41,580),(49,223),(56,556),(63,27),(70,617),(78,596),(85,119),(100,599),(107,1439),(115,1443),(122,1090),(130,1094),(138,1371),(146,1375),(162,407),(170,1761),(178,1765),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1321),(350,1325),(365,592),(366,331)]

def row119 : List (Nat × Nat) := [(26,817),(41,580),(49,223),(56,556),(63,27),(70,617),(78,596),(85,119),(100,599),(107,1441),(115,1445),(122,1090),(130,1094),(138,1371),(146,1375),(162,407),(170,1761),(178,1765),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1323),(350,1327),(361,592)]

def row120 : List (Nat × Nat) := [(26,817),(41,580),(49,223),(56,725),(63,292),(70,617),(78,596),(85,119),(100,599),(107,1441),(115,1445),(122,1090),(130,1094),(138,1371),(146,1375),(162,407),(170,1761),(178,1765),(194,96),(210,636),(226,468),(242,196),(257,155),(288,20),(319,552),(334,1323),(350,1327),(356,592)]

def row121 : List (Nat × Nat) := [(41,165),(49,304),(56,66),(63,583),(70,227),(85,555),(92,1338),(100,1342),(107,1639),(115,1643),(122,1020),(130,1024),(138,1415),(146,1419),(154,1667),(162,1671),(170,1141),(178,1145),(186,1306),(194,1310),(202,1713),(210,1717),(226,238),(242,570),(257,97),(288,593),(303,1659),(319,1663),(335,69),(350,115),(351,592)]

def row122 : List (Nat × Nat) := [(41,165),(49,304),(56,66),(63,583),(70,227),(85,555),(92,1340),(100,1344),(107,1639),(115,1643),(122,1020),(130,1024),(138,1415),(146,1419),(154,1667),(162,1671),(170,1141),(178,1145),(186,1306),(194,1310),(202,1713),(210,1717),(226,238),(242,570),(257,97),(288,593),(303,1661),(319,1665),(335,69),(346,115)]

def row123 : List (Nat × Nat) := [(41,165),(49,304),(56,66),(63,583),(70,227),(85,555),(92,1340),(100,1344),(107,1639),(115,1643),(122,1020),(130,1024),(138,1415),(146,1419),(154,1667),(162,1671),(170,1141),(178,1145),(186,1306),(194,1310),(202,1713),(210,1717),(226,238),(242,570),(257,97),(288,593),(303,1661),(319,1665),(335,69),(341,115)]

def row124 : List (Nat × Nat) := [(41,258),(56,384),(63,1028),(70,1032),(77,1524),(85,1528),(92,1194),(100,1198),(107,1641),(115,1645),(122,1022),(130,1026),(138,1417),(146,1421),(154,1669),(162,1673),(170,1143),(178,1147),(186,1308),(194,1312),(202,1715),(210,1719),(226,238),(242,570),(257,97),(265,1743),(273,1747),(280,931),(288,935),(296,1556),(304,1560),(319,144),(336,501)]

def row125 : List (Nat × Nat) := [(41,258),(56,384),(63,1030),(70,1034),(77,1526),(85,1530),(92,1196),(100,1200),(107,1641),(115,1645),(122,1022),(130,1026),(138,1417),(146,1421),(154,1669),(162,1673),(170,1143),(178,1147),(186,1308),(194,1312),(202,1715),(210,1719),(226,238),(242,570),(257,97),(265,1743),(273,1747),(280,931),(288,935),(296,1556),(304,1560),(319,144),(331,501)]

def row126 : List (Nat × Nat) := [(41,258),(56,384),(63,1030),(70,1034),(77,1526),(85,1530),(92,1196),(100,1200),(107,1641),(115,1645),(122,1022),(130,1026),(138,1417),(146,1421),(154,1669),(162,1673),(170,1143),(178,1147),(186,1308),(194,1312),(202,1715),(210,1719),(226,238),(242,570),(257,97),(265,1743),(273,1747),(280,931),(288,935),(296,1556),(304,1560),(319,144),(326,501)]

def row127 : List (Nat × Nat) := [(31,1059),(44,1063),(57,939),(70,943),(77,1805),(85,1809),(92,1698),(100,1702),(107,1500),(115,1504),(122,1767),(130,1771),(138,923),(146,927),(154,1470),(162,1474),(170,1493),(178,1497),(186,1516),(194,1520),(202,1008),(210,1012),(218,1270),(222,2054),(226,2056),(234,963),(238,1950),(242,1952),(245,2042),(249,2043),(253,2044),(257,2046),(265,1745),(273,1749),(280,933),(288,937),(296,1558),(304,1562),(319,144),(321,154)]

def row128 : List (Nat × Nat) := [(31,1059),(44,1063),(57,941),(70,945),(77,1805),(85,1809),(92,1698),(100,1702),(107,1500),(115,1504),(122,1767),(130,1771),(138,923),(146,927),(154,1470),(162,1474),(170,1493),(178,1497),(186,1516),(194,1520),(202,1008),(210,1012),(218,1270),(222,2055),(226,2057),(234,963),(238,1951),(242,1953),(243,2175),(245,2177),(247,2179),(249,2181),(253,2045),(257,2047),(265,1745),(273,1749),(280,933),(288,937),(296,1558),(304,1562),(316,144)]

def row129 : List (Nat × Nat) := [(31,1059),(44,1063),(57,941),(70,945),(77,1805),(85,1809),(92,1698),(100,1702),(107,1500),(115,1504),(122,1767),(130,1771),(138,923),(146,927),(154,1470),(162,1474),(170,1493),(178,1497),(186,1516),(194,1520),(202,1008),(210,1012),(218,1270),(222,2055),(226,2057),(234,963),(238,1951),(242,1953),(243,2176),(245,2178),(247,2180),(249,2182),(253,2045),(257,2047),(265,1745),(273,1749),(280,933),(288,937),(296,1558),(304,1562),(311,144)]

def row130 : List (Nat × Nat) := [(31,1061),(44,1065),(57,1782),(70,1786),(77,1807),(85,1811),(92,1700),(100,1704),(107,1502),(115,1506),(122,1769),(130,1773),(138,925),(146,929),(154,1472),(162,1476),(170,1495),(174,2092),(178,2094),(186,1518),(194,1522),(202,1010),(206,1958),(210,1960),(214,2052),(218,2053),(220,2184),(222,2185),(223,2247),(224,2248),(225,2249),(226,2250),(230,1946),(234,1948),(242,967),(249,1226),(257,1229),(264,1609),(272,1613),(286,418),(301,84),(306,277)]

def row131 : List (Nat × Nat) := [(31,1061),(44,1065),(57,1784),(70,1788),(77,1807),(85,1811),(92,1700),(100,1704),(107,1502),(115,1506),(122,1769),(130,1773),(138,925),(146,929),(154,1472),(162,1476),(170,1495),(174,2093),(178,2095),(186,1518),(194,1522),(202,1010),(206,1959),(210,1961),(212,2183),(213,2212),(214,2228),(215,2231),(216,2232),(217,2235),(218,2236),(219,2239),(220,2240),(221,2243),(222,2244),(223,2251),(224,2252),(225,2253),(226,2254),(230,1947),(234,1949),(242,967),(249,1226),(257,1229),(264,1609),(272,1613),(286,418),(301,84)]

def row132 : List (Nat × Nat) := [(31,1061),(44,1065),(57,1784),(70,1788),(77,1807),(85,1811),(92,1700),(100,1704),(107,1502),(115,1506),(122,1769),(130,1773),(138,925),(146,929),(154,1472),(162,1476),(170,1495),(174,2093),(178,2095),(186,1518),(194,1522),(202,1010),(206,1959),(210,1961),(211,2226),(212,2227),(213,2229),(214,2230),(215,2233),(216,2234),(217,2237),(218,2238),(219,2241),(220,2242),(221,2245),(222,2246),(224,2186),(226,2187),(230,1947),(234,1949),(242,967),(249,1226),(257,1229),(264,1609),(272,1613),(286,418),(296,84)]

def row133 : List (Nat × Nat) := [(44,527),(57,1275),(70,1279),(77,1447),(85,1451),(92,1751),(100,1755),(107,1186),(115,1190),(122,1202),(130,1206),(138,1775),(146,1779),(154,1164),(162,1167),(170,1255),(178,1259),(186,1262),(194,1266),(198,2124),(200,2203),(201,2217),(202,2261),(203,2278),(204,2279),(205,2280),(206,2281),(207,2286),(208,2287),(209,2288),(210,2289),(218,1111),(226,1115),(227,2221),(228,2222),(229,2223),(230,2224),(231,2225),(232,2211),(234,2174),(242,1160),(249,1000),(257,1004),(264,1611),(272,1615),(286,418),(291,84)]

def row134 : List (Nat × Nat) := [(44,527),(57,1275),(70,1279),(77,1447),(85,1451),(92,1751),(100,1755),(107,1186),(115,1190),(122,1202),(130,1206),(138,1775),(146,1779),(154,1164),(162,1167),(170,1255),(178,1259),(186,1262),(194,1266),(195,2257),(196,2258),(197,2259),(198,2260),(199,2262),(200,2263),(201,2264),(202,2265),(203,2282),(204,2283),(205,2284),(206,2285),(207,2290),(208,2291),(210,2206),(218,1111),(226,1115),(230,2028),(234,2029),(242,1160),(249,1000),(257,1004),(264,1611),(272,1615),(286,418)]

def row135 : List (Nat × Nat) := [(44,527),(57,1277),(70,1281),(77,1449),(85,1453),(92,1753),(100,1757),(107,1188),(115,1192),(122,1204),(130,1208),(138,1777),(142,2148),(146,2150),(150,2030),(154,2032),(158,2034),(162,2036),(170,1257),(174,2048),(178,2050),(186,1264),(194,1268),(195,2266),(196,2267),(197,2268),(198,2269),(199,2274),(200,2275),(201,2276),(202,2277),(203,2292),(204,2218),(206,2207),(210,2127),(218,1113),(226,1117),(234,1158),(242,1162),(249,1002),(257,1006),(264,1611),(272,1615),(281,418)]

def row136 : List (Nat × Nat) := [(44,527),(57,1277),(70,1281),(77,1449),(85,1453),(92,1753),(100,1757),(107,1188),(115,1192),(122,1204),(130,1208),(138,1777),(142,2149),(146,2151),(150,2031),(154,2033),(158,2035),(162,2037),(170,1257),(174,2049),(178,2051),(186,1264),(194,1268),(195,2270),(196,2271),(197,2272),(198,2273),(202,2125),(206,2126),(210,2128),(218,1113),(226,1117),(234,1158),(242,1162),(249,1002),(257,1006),(271,244),(276,423)]

def row137 : List (Nat × Nat) := [(44,527),(57,1277),(70,1281),(77,1449),(85,1453),(92,1753),(100,1757),(107,1188),(115,1192),(122,1204),(130,1208),(138,1777),(142,2149),(146,2151),(150,2031),(154,2033),(158,2035),(162,2037),(170,1257),(174,2049),(178,2051),(186,1264),(194,1268),(196,2204),(198,2205),(202,2125),(206,2126),(210,2128),(218,1113),(226,1117),(234,1158),(242,1162),(249,1002),(257,1006),(271,244)]

def row138 : List (Nat × Nat) := [(37,546),(50,466),(57,1119),(64,1123),(71,1423),(78,1427),(85,1721),(93,1725),(108,456),(115,992),(123,996),(130,1247),(137,1251),(144,1563),(152,1567),(159,1376),(167,1380),(170,2063),(174,2067),(182,1356),(185,2085),(189,2089),(197,1480),(200,2013),(204,2017),(212,1129),(219,1361),(227,1365),(242,142),(257,98),(266,244)]

def row139 : List (Nat × Nat) := [(37,546),(50,466),(57,1119),(64,1123),(71,1423),(78,1427),(85,1721),(93,1725),(108,456),(115,992),(123,996),(130,1247),(137,1251),(144,1563),(152,1567),(159,1376),(167,1380),(170,2065),(174,2069),(182,1356),(185,2087),(189,2091),(197,1480),(200,2015),(204,2019),(212,1129),(219,1361),(227,1365),(242,142),(257,98),(261,244)]

def row140 : List (Nat × Nat) := [(37,546),(50,466),(57,1119),(64,1123),(71,1423),(78,1427),(85,1721),(93,1725),(108,456),(115,992),(123,996),(130,1247),(137,1251),(144,1565),(152,1569),(159,1378),(167,1382),(174,1354),(182,1358),(189,1478),(197,1482),(204,1127),(212,1131),(219,1363),(227,1367),(242,142),(256,98)]

def row141 : List (Nat × Nat) := [(37,546),(50,466),(57,1121),(64,1125),(71,1425),(78,1429),(85,1723),(93,1727),(108,456),(115,994),(123,998),(130,1249),(137,1253),(144,1565),(152,1569),(159,1378),(167,1382),(174,1354),(182,1358),(189,1478),(197,1482),(204,1127),(212,1131),(219,1363),(227,1367),(242,142),(251,98)]

def row142 : List (Nat × Nat) := [(37,546),(50,466),(57,1121),(64,1125),(71,1425),(78,1429),(85,1723),(93,1727),(108,456),(115,994),(123,998),(130,1249),(137,1253),(144,1079),(152,1083),(159,1571),(167,1575),(170,2137),(174,2139),(182,1731),(185,1955),(189,1957),(197,987),(204,1548),(212,1552),(227,136),(246,474)]

def row143 : List (Nat × Nat) := [(37,546),(50,466),(57,1121),(64,1125),(71,1425),(78,1429),(85,1723),(93,1727),(108,456),(115,994),(123,998),(130,1249),(137,1253),(144,1081),(152,1085),(159,1573),(167,1577),(174,1729),(182,1733),(189,985),(197,989),(204,1550),(212,1554),(227,136),(241,474)]

def row144 : List (Nat × Nat) := [(50,111),(57,1170),(64,1174),(71,1314),(78,1318),(93,420),(100,1651),(108,1655),(115,1217),(123,1221),(130,1736),(133,2140),(137,2144),(144,1081),(152,1085),(159,1573),(167,1577),(174,1729),(182,1733),(189,985),(197,989),(204,1550),(212,1554),(227,136),(236,474)]

def row145 : List (Nat × Nat) := [(50,111),(57,1170),(64,1174),(71,1314),(78,1318),(93,420),(100,1651),(108,1655),(115,1217),(123,1221),(130,1736),(133,2142),(137,2146),(140,2021),(144,2025),(152,1136),(155,2077),(159,2081),(167,1457),(174,1149),(182,1153),(189,1239),(197,1243),(219,314),(231,76)]

def row146 : List (Nat × Nat) := [(50,111),(57,1170),(64,1174),(71,1314),(78,1318),(93,420),(100,1651),(108,1655),(115,1217),(123,1221),(130,1736),(133,2142),(137,2146),(140,2023),(144,2027),(152,1136),(155,2079),(159,2083),(167,1457),(174,1149),(182,1153),(189,1239),(197,1243),(219,314),(226,76)]

def row147 : List (Nat × Nat) := [(38,969),(50,973),(57,1172),(64,1176),(71,1316),(78,1320),(93,420),(100,1653),(108,1657),(115,1219),(123,1223),(130,1738),(137,1741),(144,1134),(152,1138),(159,1455),(167,1459),(174,1151),(182,1155),(189,1241),(197,1245),(219,314),(221,76)]

def row148 : List (Nat × Nat) := [(38,971),(50,975),(57,1172),(64,1176),(71,1316),(78,1320),(93,420),(100,1653),(108,1657),(115,1219),(123,1223),(130,1738),(137,1741),(144,1134),(152,1138),(159,1455),(167,1459),(174,1151),(182,1155),(189,1241),(197,1245),(216,314)]

def row149 : List (Nat × Nat) := [(38,971),(50,975),(57,1172),(64,1176),(71,1316),(78,1320),(93,420),(100,1653),(108,1657),(115,1219),(123,1223),(130,1738),(137,1741),(152,619),(167,22),(182,536),(197,57),(211,574)]

def row150 : List (Nat × Nat) := [(53,295),(65,1178),(78,1182),(85,977),(93,981),(100,1067),(104,1997),(108,2001),(115,955),(123,959),(130,1072),(137,1076),(152,619),(167,22),(182,536),(197,57),(206,574)]

def row151 : List (Nat × Nat) := [(53,295),(65,1180),(78,1184),(85,977),(93,981),(100,1067),(104,1999),(108,2003),(115,955),(123,959),(130,1072),(137,1076),(152,619),(167,22),(182,536),(197,57),(201,574)]

def row152 : List (Nat × Nat) := [(53,295),(65,1180),(78,1184),(85,977),(93,981),(100,1067),(104,1999),(108,2003),(115,955),(123,959),(130,1072),(137,1076),(145,1407),(154,1411),(162,1675),(171,1679),(188,163),(196,603)]

def row153 : List (Nat × Nat) := [(53,310),(78,18),(85,979),(93,983),(96,1989),(100,1993),(104,2004),(108,2007),(115,957),(123,961),(130,1074),(137,1078),(145,1407),(154,1411),(162,1675),(171,1679),(188,163),(191,603)]

def row154 : List (Nat × Nat) := [(53,310),(78,18),(85,979),(93,983),(96,1991),(100,1995),(104,2006),(106,2166),(108,2168),(115,957),(123,961),(130,1074),(137,1078),(145,1409),(154,1413),(162,1677),(171,1681),(186,163)]

def row155 : List (Nat × Nat) := [(53,310),(78,18),(85,979),(93,983),(96,1991),(100,1995),(104,2006),(106,2167),(108,2169),(115,957),(123,961),(130,1074),(137,1078),(145,1409),(154,1413),(162,1677),(171,1681),(181,163)]

def row156 : List (Nat × Nat) := [(43,1593),(54,1597),(66,530),(78,333),(85,1587),(89,2104),(93,2108),(96,1962),(100,1966),(104,1978),(108,1982),(115,1485),(123,1489),(137,99),(154,296),(171,177),(176,560)]

def row157 : List (Nat × Nat) := [(43,1593),(54,1597),(66,530),(78,333),(85,1587),(89,2106),(93,2110),(96,1964),(100,1968),(104,1980),(108,1984),(115,1485),(123,1489),(137,99),(154,296),(171,177)]

def row158 : List (Nat × Nat) := [(43,1595),(54,1599),(66,530),(78,333),(85,1589),(89,2111),(93,2114),(96,1970),(100,1974),(108,1018),(115,1487),(123,1491),(137,99),(154,296),(166,177)]

def row159 : List (Nat × Nat) := [(43,1595),(54,1599),(66,530),(78,333),(85,1589),(89,2113),(93,2115),(96,1972),(100,1976),(108,1018),(115,1487),(123,1491),(137,99),(154,157),(161,267)]

def row160 : List (Nat × Nat) := [(43,1595),(54,1599),(66,530),(78,333),(85,1589),(89,2113),(93,2115),(96,1972),(100,1976),(108,1018),(115,1487),(123,1491),(137,99),(154,157),(156,267)]

def row161 : List (Nat × Nat) := [(60,572),(85,198),(98,1431),(111,1435),(137,380),(151,157)]

def row162 : List (Nat × Nat) := [(60,572),(85,198),(98,1431),(111,1435),(137,380),(146,157)]

def row163 : List (Nat × Nat) := [(60,572),(85,198),(98,1431),(111,1435),(137,380),(141,325)]

def row164 : List (Nat × Nat) := [(60,572),(85,198),(98,1433),(111,1437),(136,380)]

def row165 : List (Nat × Nat) := [(60,572),(85,198),(98,1433),(111,1437),(131,380)]

def row166 : List (Nat × Nat) := [(60,572),(85,198),(98,1433),(111,1437),(126,380)]

def row167 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(121,578)]

def row168 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(116,578)]

def row169 : List (Nat × Nat) := [(61,135),(85,508),(108,561),(111,578)]

def row170 : List (Nat × Nat) := [(61,135),(85,508),(106,561)]

def row171 : List (Nat × Nat) := [(61,135),(85,508),(101,561)]

def row172 : List (Nat × Nat) := [(61,135),(85,508),(96,561)]

def row173 : List (Nat × Nat) := [(44,2129),(48,2131),(55,1686),(69,156),(85,65),(91,40)]

def row174 : List (Nat × Nat) := [(44,2130),(48,2132),(55,1686),(69,156),(85,65),(86,40)]

def row175 : List (Nat × Nat) := [(44,2130),(48,2132),(55,1686),(69,156),(81,65)]

def row176 : List (Nat × Nat) := [(48,1684),(55,1688),(69,156),(76,65)]

def row177 : List (Nat × Nat) := [(48,1684),(55,1688),(69,156),(71,75)]

def row178 : List (Nat × Nat) := [(48,1684),(55,1688),(66,156)]

def row179 : List (Nat × Nat) := [(56,476),(61,356)]

def row180 : List (Nat × Nat) := [(56,476)]

def row181 : List (Nat × Nat) := [(51,476)]

def row182 : List (Nat × Nat) := [(46,476)]

def rowsT2 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 51 then (bif Nat.ble j 25 then (bif Nat.ble j 12 then (bif Nat.ble j 5 then (bif Nat.ble j 2 then (bif Nat.ble j 0 then row0 else (bif Nat.ble j 1 then row0 else row0)) else (bif Nat.ble j 3 then row0 else (bif Nat.ble j 4 then row0 else row0))) else (bif Nat.ble j 8 then (bif Nat.ble j 6 then row94 else (bif Nat.ble j 7 then row95 else row96)) else (bif Nat.ble j 10 then (bif Nat.ble j 9 then row97 else row98) else (bif Nat.ble j 11 then row99 else row100)))) else (bif Nat.ble j 18 then (bif Nat.ble j 15 then (bif Nat.ble j 13 then row101 else (bif Nat.ble j 14 then row102 else row103)) else (bif Nat.ble j 16 then row104 else (bif Nat.ble j 17 then row105 else row106))) else (bif Nat.ble j 21 then (bif Nat.ble j 19 then row107 else (bif Nat.ble j 20 then row108 else row109)) else (bif Nat.ble j 23 then (bif Nat.ble j 22 then row110 else row111) else (bif Nat.ble j 24 then row112 else row113))))) else (bif Nat.ble j 38 then (bif Nat.ble j 31 then (bif Nat.ble j 28 then (bif Nat.ble j 26 then row114 else (bif Nat.ble j 27 then row115 else row116)) else (bif Nat.ble j 29 then row117 else (bif Nat.ble j 30 then row118 else row119))) else (bif Nat.ble j 34 then (bif Nat.ble j 32 then row120 else (bif Nat.ble j 33 then row121 else row122)) else (bif Nat.ble j 36 then (bif Nat.ble j 35 then row123 else row124) else (bif Nat.ble j 37 then row125 else row126)))) else (bif Nat.ble j 44 then (bif Nat.ble j 41 then (bif Nat.ble j 39 then row127 else (bif Nat.ble j 40 then row128 else row129)) else (bif Nat.ble j 42 then row130 else (bif Nat.ble j 43 then row131 else row132))) else (bif Nat.ble j 47 then (bif Nat.ble j 45 then row133 else (bif Nat.ble j 46 then row134 else row135)) else (bif Nat.ble j 49 then (bif Nat.ble j 48 then row136 else row137) else (bif Nat.ble j 50 then row138 else row139)))))) else (bif Nat.ble j 77 then (bif Nat.ble j 64 then (bif Nat.ble j 57 then (bif Nat.ble j 54 then (bif Nat.ble j 52 then row140 else (bif Nat.ble j 53 then row141 else row142)) else (bif Nat.ble j 55 then row143 else (bif Nat.ble j 56 then row144 else row145))) else (bif Nat.ble j 60 then (bif Nat.ble j 58 then row146 else (bif Nat.ble j 59 then row147 else row148)) else (bif Nat.ble j 62 then (bif Nat.ble j 61 then row149 else row150) else (bif Nat.ble j 63 then row151 else row152)))) else (bif Nat.ble j 70 then (bif Nat.ble j 67 then (bif Nat.ble j 65 then row153 else (bif Nat.ble j 66 then row154 else row155)) else (bif Nat.ble j 68 then row156 else (bif Nat.ble j 69 then row157 else row158))) else (bif Nat.ble j 73 then (bif Nat.ble j 71 then row159 else (bif Nat.ble j 72 then row160 else row161)) else (bif Nat.ble j 75 then (bif Nat.ble j 74 then row162 else row163) else (bif Nat.ble j 76 then row164 else row165))))) else (bif Nat.ble j 90 then (bif Nat.ble j 83 then (bif Nat.ble j 80 then (bif Nat.ble j 78 then row166 else (bif Nat.ble j 79 then row167 else row168)) else (bif Nat.ble j 81 then row169 else (bif Nat.ble j 82 then row170 else row171))) else (bif Nat.ble j 86 then (bif Nat.ble j 84 then row172 else (bif Nat.ble j 85 then row173 else row174)) else (bif Nat.ble j 88 then (bif Nat.ble j 87 then row175 else row176) else (bif Nat.ble j 89 then row177 else row178)))) else (bif Nat.ble j 96 then (bif Nat.ble j 93 then (bif Nat.ble j 91 then row179 else (bif Nat.ble j 92 then row180 else row181)) else (bif Nat.ble j 94 then row182 else (bif Nat.ble j 95 then row0 else row0))) else (bif Nat.ble j 99 then (bif Nat.ble j 97 then row0 else (bif Nat.ble j 98 then row0 else row0)) else (bif Nat.ble j 101 then (bif Nat.ble j 100 then row0 else row0) else (bif Nat.ble j 102 then row0 else row0)))))))

def row183 : List (Nat × Nat) := [(17,1820),(20,1821),(25,794),(35,785),(51,862),(67,767),(83,661),(99,670),(107,1813),(115,1817),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(462,639)]

def row184 : List (Nat × Nat) := [(11,863),(19,714),(23,1838),(27,1841),(31,1832),(35,1835),(51,862),(67,767),(83,661),(99,670),(107,1813),(115,1817),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(457,639)]

def row185 : List (Nat × Nat) := [(7,653),(11,863),(19,714),(23,1839),(27,1842),(31,1833),(35,1836),(51,862),(67,767),(83,661),(99,670),(107,1813),(115,1817),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840),(452,639)]

def row186 : List (Nat × Nat) := [(11,844),(19,887),(23,1839),(27,1842),(31,1833),(35,1836),(51,652),(67,834),(83,775),(99,670),(107,1815),(115,1819),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(447,840)]

def row187 : List (Nat × Nat) := [(19,894),(35,722),(51,652),(67,834),(83,775),(99,670),(107,1815),(115,1819),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(442,840)]

def row188 : List (Nat × Nat) := [(19,894),(35,722),(51,652),(67,834),(83,775),(99,670),(107,1815),(115,1819),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(437,840)]

def row189 : List (Nat × Nat) := [(21,829),(36,656),(44,1906),(52,1910),(67,640),(83,754),(99,669),(115,884),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(321,842),(384,729),(432,840)]

def row190 : List (Nat × Nat) := [(21,829),(36,656),(44,1908),(52,1912),(67,640),(83,754),(99,669),(115,884),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(427,895)]

def row191 : List (Nat × Nat) := [(21,829),(36,656),(44,1908),(52,1912),(67,640),(83,754),(99,669),(115,884),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(422,895)]

def row192 : List (Nat × Nat) := [(21,829),(28,1870),(36,1874),(44,890),(52,674),(67,789),(83,694),(99,868),(115,860),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(417,895)]

def row193 : List (Nat × Nat) := [(21,829),(28,1872),(36,1876),(44,890),(52,674),(67,789),(83,694),(99,868),(115,860),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(412,895)]

def row194 : List (Nat × Nat) := [(21,829),(28,1872),(36,1876),(44,890),(52,674),(67,789),(83,694),(99,868),(115,860),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(407,895)]

def row195 : List (Nat × Nat) := [(22,917),(36,857),(52,797),(67,820),(75,763),(83,721),(91,180),(99,800),(115,743),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(402,895)]

def row196 : List (Nat × Nat) := [(22,917),(36,857),(52,797),(67,820),(75,763),(83,721),(91,180),(99,800),(115,743),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(397,895)]

def row197 : List (Nat × Nat) := [(22,917),(36,857),(52,797),(67,820),(75,763),(83,893),(91,180),(99,800),(115,743),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(392,879)]

def row198 : List (Nat × Nat) := [(22,819),(36,649),(52,760),(60,741),(67,719),(75,920),(83,909),(91,219),(99,676),(115,224),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(384,237),(387,879)]

def row199 : List (Nat × Nat) := [(22,819),(36,649),(52,760),(60,741),(67,719),(75,920),(83,909),(91,219),(99,676),(115,224),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(382,237)]

def row200 : List (Nat × Nat) := [(22,819),(36,649),(52,760),(60,682),(67,761),(75,851),(83,736),(91,219),(99,676),(115,224),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(377,237)]

def row201 : List (Nat × Nat) := [(26,903),(41,855),(49,865),(56,807),(63,788),(70,118),(78,262),(85,512),(93,539),(100,147),(115,285),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(289,409),(321,907),(372,237)]

def row202 : List (Nat × Nat) := [(26,903),(41,855),(49,865),(56,807),(63,788),(70,118),(78,262),(85,512),(93,539),(100,147),(115,285),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(289,409),(321,907),(367,237)]

def row203 : List (Nat × Nat) := [(26,903),(41,855),(49,655),(56,750),(63,648),(70,856),(78,668),(85,512),(93,539),(100,147),(115,285),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,20),(319,552),(334,1322),(350,1326),(362,551)]

def row204 : List (Nat × Nat) := [(26,903),(34,872),(41,779),(49,690),(56,23),(63,490),(70,278),(78,261),(85,164),(100,511),(115,383),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,20),(319,552),(334,1322),(350,1326),(357,551)]

def row205 : List (Nat × Nat) := [(26,903),(34,872),(41,779),(49,690),(56,23),(63,490),(70,278),(78,261),(85,164),(100,511),(115,383),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,20),(319,552),(334,1324),(350,1328),(352,551)]

def row206 : List (Nat × Nat) := [(26,903),(34,872),(41,779),(49,665),(56,23),(63,490),(70,278),(78,261),(85,164),(100,511),(115,383),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,20),(319,552),(334,1324),(347,1328)]

def row207 : List (Nat × Nat) := [(21,770),(28,916),(41,796),(49,818),(56,827),(63,496),(70,518),(85,553),(100,627),(115,416),(122,1050),(130,1054),(138,1600),(146,1604),(154,1345),(162,1349),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1632),(257,1636),(288,593),(303,1659),(319,1663),(335,69),(342,115)]

def row208 : List (Nat × Nat) := [(21,770),(28,916),(41,796),(49,818),(56,827),(63,496),(70,518),(85,553),(100,627),(115,416),(122,1050),(130,1054),(138,1600),(146,1604),(154,1345),(162,1349),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1632),(257,1636),(288,593),(303,1661),(319,1665),(335,69),(337,115)]

def row209 : List (Nat × Nat) := [(21,836),(28,916),(41,796),(49,818),(56,827),(63,496),(70,518),(85,553),(100,627),(115,416),(122,1050),(130,1054),(138,1600),(146,1604),(154,1345),(162,1349),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1632),(257,1636),(288,593),(303,1661),(319,1665),(332,69)]

def row210 : List (Nat × Nat) := [(28,393),(41,759),(56,104),(70,248),(85,366),(100,348),(115,416),(122,1052),(130,1056),(138,1602),(146,1606),(154,1347),(162,1351),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1634),(253,2116),(257,2118),(265,1743),(273,1747),(280,931),(288,935),(296,1556),(304,1560),(319,144),(327,501)]

def row211 : List (Nat × Nat) := [(28,393),(41,759),(56,104),(70,248),(85,366),(100,348),(115,416),(122,1052),(130,1056),(138,1602),(146,1606),(154,1347),(162,1351),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1634),(253,2117),(257,2119),(265,1743),(273,1747),(280,931),(288,935),(296,1556),(304,1560),(319,144),(322,501)]

def row212 : List (Nat × Nat) := [(28,393),(41,759),(56,104),(70,248),(85,366),(100,348),(115,416),(122,1052),(130,1056),(138,1602),(146,1606),(154,1347),(162,1351),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1634),(253,2117),(257,2119),(265,1743),(273,1747),(280,931),(288,935),(296,1556),(304,1560),(317,144)]

def row213 : List (Nat × Nat) := [(31,823),(44,910),(70,454),(85,626),(100,26),(107,1531),(115,1535),(130,601),(146,397),(154,1539),(162,1543),(178,435),(186,1095),(194,1099),(210,205),(218,1461),(226,1465),(230,2008),(234,2010),(242,1106),(257,140),(265,1745),(273,1749),(280,933),(288,937),(296,1558),(304,1562),(312,144)]

def row214 : List (Nat × Nat) := [(31,823),(44,910),(70,454),(85,626),(100,26),(107,1531),(115,1535),(130,601),(146,397),(154,1539),(162,1543),(178,435),(186,1095),(194,1099),(210,205),(218,1461),(226,1465),(230,2009),(234,2011),(242,1106),(257,140),(265,1745),(273,1749),(280,933),(288,937),(296,1558),(304,1562),(307,144)]

def row215 : List (Nat × Nat) := [(31,823),(44,910),(70,454),(85,626),(100,26),(107,1531),(115,1535),(130,601),(146,397),(154,1539),(162,1543),(178,435),(186,1095),(194,1099),(210,205),(218,1461),(226,1465),(230,2009),(234,2011),(242,1106),(257,140),(265,1745),(273,1749),(280,933),(288,937),(296,1558),(302,1562)]

def row216 : List (Nat × Nat) := [(31,833),(44,910),(70,189),(85,626),(100,26),(107,1533),(115,1537),(130,289),(146,397),(154,1541),(162,1545),(178,435),(186,1097),(194,1101),(210,205),(218,1463),(226,1467),(234,1104),(242,1108),(257,140),(272,452),(286,602),(297,629)]

def row217 : List (Nat × Nat) := [(31,833),(44,910),(70,189),(85,626),(100,26),(107,1533),(115,1537),(130,289),(146,397),(154,1541),(162,1545),(178,435),(186,1097),(194,1101),(210,205),(218,1463),(226,1467),(234,1104),(242,1108),(257,140),(272,452),(286,602),(292,629)]

def row218 : List (Nat × Nat) := [(31,833),(44,910),(70,189),(85,626),(100,26),(107,1533),(115,1537),(130,289),(146,397),(154,1541),(162,1545),(178,435),(186,1097),(194,1101),(210,205),(218,1463),(226,1467),(234,1104),(242,1108),(257,140),(272,452),(286,602),(287,629)]

def row219 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1329),(162,1333),(178,419),(194,299),(210,45),(211,2219),(212,2220),(214,2156),(218,1987),(226,1046),(227,2293),(228,2294),(230,2208),(234,2134),(242,1708),(257,2),(272,452),(282,602)]

def row220 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1329),(162,1333),(178,419),(194,299),(210,45),(214,1986),(218,1988),(226,1046),(230,2133),(234,2135),(242,1708),(257,2),(272,452),(277,602)]

def row221 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1331),(162,1335),(178,419),(194,299),(210,45),(218,1044),(226,1048),(234,1706),(242,1710),(257,2),(272,452)]

def row222 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1331),(162,1335),(178,419),(194,299),(210,45),(218,1044),(226,1048),(234,1706),(242,1710),(257,2),(267,541)]

def row223 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1331),(162,1335),(178,419),(194,299),(210,45),(218,1044),(226,1048),(234,1706),(242,1710),(257,2),(262,541)]

def row224 : List (Nat × Nat) := [(37,546),(50,466),(57,1119),(64,1123),(71,1423),(78,1427),(85,1721),(93,1725),(108,456),(115,992),(123,996),(130,1247),(137,1251),(144,1564),(152,1568),(159,1377),(167,1381),(174,1353),(182,1357),(189,1477),(197,1481),(204,1126),(212,1130),(227,217),(242,317),(257,98)]

def row225 : List (Nat × Nat) := [(37,546),(50,466),(57,1119),(64,1123),(71,1423),(78,1427),(85,1721),(93,1725),(108,456),(115,992),(123,996),(130,1247),(137,1251),(144,1564),(152,1568),(159,1377),(167,1381),(174,1353),(182,1357),(189,1477),(197,1481),(204,1126),(212,1130),(227,217),(242,317),(252,98)]

def row226 : List (Nat × Nat) := [(37,546),(50,466),(57,1119),(64,1123),(71,1423),(78,1427),(85,1721),(93,1725),(108,456),(115,992),(123,996),(130,1247),(137,1251),(144,1566),(152,1570),(159,1379),(167,1383),(174,1355),(182,1359),(189,1479),(197,1483),(204,1128),(212,1132),(227,217),(242,317),(247,98)]

def row227 : List (Nat × Nat) := [(37,546),(50,466),(57,1121),(64,1125),(71,1425),(78,1429),(85,1723),(93,1727),(108,456),(115,994),(123,998),(130,1249),(137,1253),(144,1566),(152,1570),(159,1379),(167,1383),(174,1355),(182,1359),(189,1479),(197,1483),(204,1128),(212,1132),(227,217),(242,317)]

def row228 : List (Nat × Nat) := [(37,546),(50,466),(57,1121),(64,1125),(71,1425),(78,1429),(85,1723),(93,1727),(108,456),(115,994),(123,998),(130,1249),(137,1253),(144,1080),(152,1084),(159,1572),(167,1576),(174,1728),(182,1732),(189,984),(197,988),(212,260),(227,136),(237,184)]

def row229 : List (Nat × Nat) := [(37,546),(50,466),(57,1121),(64,1125),(71,1425),(78,1429),(85,1723),(93,1727),(108,456),(115,994),(123,998),(130,1249),(137,1253),(144,1082),(152,1086),(159,1574),(167,1578),(174,1730),(182,1734),(189,986),(197,990),(212,260),(227,136),(232,184)]

def row230 : List (Nat × Nat) := [(50,111),(57,1170),(64,1174),(71,1314),(78,1318),(93,420),(100,1651),(108,1655),(115,1217),(123,1221),(130,1736),(133,2141),(137,2145),(144,1082),(152,1086),(159,1574),(167,1578),(174,1730),(182,1734),(189,986),(197,990),(212,260),(227,136)]

def row231 : List (Nat × Nat) := [(50,111),(57,1170),(64,1174),(71,1314),(78,1318),(93,420),(100,1651),(108,1655),(115,1217),(123,1221),(130,1736),(133,2143),(137,2147),(144,1133),(152,1137),(159,1454),(167,1458),(182,315),(197,1),(219,314),(222,76)]

def row232 : List (Nat × Nat) := [(50,111),(57,1170),(64,1174),(71,1314),(78,1318),(93,420),(100,1651),(108,1655),(115,1217),(123,1221),(130,1736),(133,2143),(137,2147),(144,1133),(152,1137),(159,1454),(167,1458),(182,315),(197,1),(217,314)]

def row233 : List (Nat × Nat) := [(38,969),(50,973),(57,1172),(64,1176),(71,1316),(78,1320),(93,420),(100,1653),(108,1657),(115,1219),(123,1223),(130,1738),(137,1741),(144,1135),(152,1139),(159,1456),(167,1460),(182,315),(197,1),(212,314)]

def row234 : List (Nat × Nat) := [(38,971),(50,975),(57,1172),(64,1176),(71,1316),(78,1320),(93,420),(100,1653),(108,1657),(115,1219),(123,1223),(130,1738),(137,1741),(144,1135),(152,1139),(159,1456),(167,1460),(182,315),(197,1),(207,314)]

def row235 : List (Nat × Nat) := [(38,971),(50,975),(57,1172),(64,1176),(71,1316),(78,1320),(93,420),(100,1653),(108,1657),(115,1219),(123,1223),(130,1738),(137,1741),(152,619),(167,22),(182,298),(197,57),(202,574)]

def row236 : List (Nat × Nat) := [(53,295),(65,1178),(78,1182),(85,977),(93,981),(100,1067),(104,1998),(108,2002),(115,955),(123,959),(130,1072),(137,1076),(152,619),(167,22),(182,298),(197,57)]

def row237 : List (Nat × Nat) := [(53,295),(65,1180),(78,1184),(85,977),(93,981),(100,1067),(104,2000),(106,2157),(108,2159),(115,955),(123,959),(130,1072),(137,1076),(152,619),(167,22),(182,298),(192,57)]

def row238 : List (Nat × Nat) := [(53,295),(65,1180),(78,1184),(85,977),(93,981),(100,1067),(104,2000),(106,2158),(108,2160),(115,955),(123,959),(130,1072),(137,1076),(154,492),(171,78),(187,139)]

def row239 : List (Nat × Nat) := [(53,310),(78,18),(85,979),(93,983),(96,1990),(100,1994),(104,2005),(106,2165),(107,2209),(108,2210),(115,957),(123,961),(130,1074),(137,1078),(154,492),(171,78),(182,139)]

def row240 : List (Nat × Nat) := [(53,310),(78,18),(85,979),(93,983),(96,1992),(100,1996),(102,2161),(104,2163),(106,2170),(108,2172),(115,957),(123,961),(130,1074),(137,1078),(154,492),(171,78),(177,139)]

def row241 : List (Nat × Nat) := [(53,310),(78,18),(85,979),(93,983),(96,1992),(100,1996),(102,2162),(104,2164),(106,2171),(108,2173),(115,957),(123,961),(130,1074),(137,1078),(154,492),(171,78),(172,139)]

def row242 : List (Nat × Nat) := [(43,1593),(54,1597),(66,530),(78,333),(85,1587),(89,2105),(93,2109),(96,1963),(100,1967),(104,1979),(108,1983),(115,1485),(123,1489),(137,99),(154,296),(167,177)]

def row243 : List (Nat × Nat) := [(43,1593),(54,1597),(66,530),(78,333),(85,1587),(89,2107),(91,2193),(92,2214),(93,2215),(96,1965),(100,1969),(104,1981),(108,1985),(115,1485),(123,1489),(137,99),(154,296),(162,177)]

def row244 : List (Nat × Nat) := [(43,1595),(54,1599),(66,530),(78,333),(85,1589),(89,2112),(91,2198),(92,2216),(93,2256),(96,1971),(100,1975),(108,1018),(115,1487),(123,1491),(137,99),(154,296),(157,177)]

def row245 : List (Nat × Nat) := [(43,1595),(54,1599),(66,530),(78,333),(85,1589),(87,2194),(89,2196),(91,2199),(93,2201),(96,1973),(100,1977),(108,1018),(115,1487),(123,1491),(137,99),(152,157)]

def row246 : List (Nat × Nat) := [(43,1595),(54,1599),(66,530),(78,333),(85,1589),(87,2195),(89,2197),(91,2200),(93,2202),(96,1973),(100,1977),(108,1018),(115,1487),(123,1491),(137,99),(147,157)]

def row247 : List (Nat × Nat) := [(60,367),(72,1398),(85,1402),(111,280),(137,450),(142,157)]

def row248 : List (Nat × Nat) := [(60,367),(72,1398),(85,1402),(111,280),(137,450)]

def row249 : List (Nat × Nat) := [(60,367),(72,1398),(85,1402),(111,280),(132,450)]

def row250 : List (Nat × Nat) := [(60,367),(72,1400),(85,1404),(111,280),(127,450)]

def row251 : List (Nat × Nat) := [(60,367),(72,1400),(85,1404),(111,280),(122,450)]

def row252 : List (Nat × Nat) := [(60,367),(72,1400),(85,1404),(111,280),(117,450)]

def row253 : List (Nat × Nat) := [(38,2255),(40,2213),(43,2188),(49,2074),(61,1394),(85,345),(108,342),(112,578)]

def row254 : List (Nat × Nat) := [(40,2189),(43,2191),(49,2075),(61,1394),(85,345),(107,342)]

def row255 : List (Nat × Nat) := [(40,2190),(43,2192),(49,2075),(61,1394),(85,345),(102,342)]

def row256 : List (Nat × Nat) := [(49,1392),(61,1396),(85,345),(97,342)]

def row257 : List (Nat × Nat) := [(49,1392),(61,1396),(85,345),(92,342)]

def row258 : List (Nat × Nat) := [(49,1392),(61,1396),(85,345),(87,342)]

def row259 : List (Nat × Nat) := [(55,263),(69,344),(82,65)]

def row260 : List (Nat × Nat) := [(55,263),(69,344),(77,65)]

def row261 : List (Nat × Nat) := [(55,263),(69,344),(72,65)]

def row262 : List (Nat × Nat) := [(55,263),(67,344)]

def row263 : List (Nat × Nat) := [(55,263),(62,344)]

def row264 : List (Nat × Nat) := [(55,263),(57,344)]

def row265 : List (Nat × Nat) := [(52,476)]

def row266 : List (Nat × Nat) := [(47,476)]

def rowsT3 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 50 then (bif Nat.ble j 24 then (bif Nat.ble j 11 then (bif Nat.ble j 5 then (bif Nat.ble j 2 then (bif Nat.ble j 0 then row0 else (bif Nat.ble j 1 then row0 else row0)) else (bif Nat.ble j 3 then row0 else (bif Nat.ble j 4 then row0 else row0))) else (bif Nat.ble j 8 then (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)) else (bif Nat.ble j 9 then row183 else (bif Nat.ble j 10 then row184 else row185)))) else (bif Nat.ble j 17 then (bif Nat.ble j 14 then (bif Nat.ble j 12 then row186 else (bif Nat.ble j 13 then row187 else row188)) else (bif Nat.ble j 15 then row189 else (bif Nat.ble j 16 then row190 else row191))) else (bif Nat.ble j 20 then (bif Nat.ble j 18 then row192 else (bif Nat.ble j 19 then row193 else row194)) else (bif Nat.ble j 22 then (bif Nat.ble j 21 then row195 else row196) else (bif Nat.ble j 23 then row197 else row198))))) else (bif Nat.ble j 37 then (bif Nat.ble j 30 then (bif Nat.ble j 27 then (bif Nat.ble j 25 then row199 else (bif Nat.ble j 26 then row200 else row201)) else (bif Nat.ble j 28 then row202 else (bif Nat.ble j 29 then row203 else row204))) else (bif Nat.ble j 33 then (bif Nat.ble j 31 then row205 else (bif Nat.ble j 32 then row206 else row207)) else (bif Nat.ble j 35 then (bif Nat.ble j 34 then row208 else row209) else (bif Nat.ble j 36 then row210 else row211)))) else (bif Nat.ble j 43 then (bif Nat.ble j 40 then (bif Nat.ble j 38 then row212 else (bif Nat.ble j 39 then row213 else row214)) else (bif Nat.ble j 41 then row215 else (bif Nat.ble j 42 then row216 else row217))) else (bif Nat.ble j 46 then (bif Nat.ble j 44 then row218 else (bif Nat.ble j 45 then row219 else row220)) else (bif Nat.ble j 48 then (bif Nat.ble j 47 then row221 else row222) else (bif Nat.ble j 49 then row223 else row224)))))) else (bif Nat.ble j 75 then (bif Nat.ble j 62 then (bif Nat.ble j 56 then (bif Nat.ble j 53 then (bif Nat.ble j 51 then row225 else (bif Nat.ble j 52 then row226 else row227)) else (bif Nat.ble j 54 then row228 else (bif Nat.ble j 55 then row229 else row230))) else (bif Nat.ble j 59 then (bif Nat.ble j 57 then row231 else (bif Nat.ble j 58 then row232 else row233)) else (bif Nat.ble j 60 then row234 else (bif Nat.ble j 61 then row235 else row236)))) else (bif Nat.ble j 68 then (bif Nat.ble j 65 then (bif Nat.ble j 63 then row237 else (bif Nat.ble j 64 then row238 else row239)) else (bif Nat.ble j 66 then row240 else (bif Nat.ble j 67 then row241 else row242))) else (bif Nat.ble j 71 then (bif Nat.ble j 69 then row243 else (bif Nat.ble j 70 then row244 else row245)) else (bif Nat.ble j 73 then (bif Nat.ble j 72 then row246 else row247) else (bif Nat.ble j 74 then row248 else row249))))) else (bif Nat.ble j 88 then (bif Nat.ble j 81 then (bif Nat.ble j 78 then (bif Nat.ble j 76 then row250 else (bif Nat.ble j 77 then row251 else row252)) else (bif Nat.ble j 79 then row253 else (bif Nat.ble j 80 then row254 else row255))) else (bif Nat.ble j 84 then (bif Nat.ble j 82 then row256 else (bif Nat.ble j 83 then row257 else row258)) else (bif Nat.ble j 86 then (bif Nat.ble j 85 then row259 else row260) else (bif Nat.ble j 87 then row261 else row262)))) else (bif Nat.ble j 94 then (bif Nat.ble j 91 then (bif Nat.ble j 89 then row263 else (bif Nat.ble j 90 then row264 else row265)) else (bif Nat.ble j 92 then row266 else (bif Nat.ble j 93 then row0 else row0))) else (bif Nat.ble j 97 then (bif Nat.ble j 95 then row0 else (bif Nat.ble j 96 then row0 else row0)) else (bif Nat.ble j 99 then (bif Nat.ble j 98 then row0 else row0) else (bif Nat.ble j 100 then row0 else row0)))))))

def row267 : List (Nat × Nat) := [(11,844),(19,887),(23,1840),(27,1843),(31,1834),(35,1837),(51,652),(67,834),(83,775),(99,670),(107,1815),(115,1819),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(438,840)]

def row268 : List (Nat × Nat) := [(19,894),(35,722),(51,652),(67,834),(83,775),(99,670),(107,1815),(115,1819),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(433,840)]

def row269 : List (Nat × Nat) := [(19,894),(35,722),(51,652),(67,834),(83,775),(99,670),(107,1815),(115,1819),(130,811),(162,756),(194,776),(257,753),(321,842),(384,729),(428,840)]

def row270 : List (Nat × Nat) := [(21,829),(36,656),(44,1907),(52,1911),(67,640),(83,754),(99,669),(115,884),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(321,842),(384,729),(423,840)]

def row271 : List (Nat × Nat) := [(21,829),(36,656),(44,1909),(52,1913),(67,640),(83,754),(99,669),(115,884),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(418,895)]

def row272 : List (Nat × Nat) := [(21,829),(36,656),(44,1909),(52,1913),(67,640),(83,754),(99,669),(115,884),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(413,895)]

def row273 : List (Nat × Nat) := [(21,829),(28,1871),(36,1875),(44,890),(52,674),(67,789),(83,694),(99,868),(115,860),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(408,895)]

def row274 : List (Nat × Nat) := [(21,829),(28,1873),(36,1877),(44,890),(52,674),(67,789),(83,694),(99,868),(115,860),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(403,895)]

def row275 : List (Nat × Nat) := [(21,829),(28,1873),(36,1877),(44,890),(52,674),(67,789),(83,694),(99,868),(115,860),(130,83),(146,677),(162,765),(194,812),(226,919),(257,709),(289,830),(321,849),(384,237),(398,895)]

def row276 : List (Nat × Nat) := [(22,917),(36,857),(52,797),(67,820),(75,763),(83,721),(91,180),(99,800),(115,743),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(393,895)]

def row277 : List (Nat × Nat) := [(22,917),(36,857),(52,797),(67,820),(75,763),(83,721),(91,180),(99,800),(115,743),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,830),(321,849),(384,237),(388,895)]

def row278 : List (Nat × Nat) := [(22,917),(36,857),(52,797),(67,820),(75,763),(83,893),(91,180),(99,800),(115,743),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(383,237)]

def row279 : List (Nat × Nat) := [(22,819),(36,649),(52,760),(60,741),(67,891),(75,821),(83,909),(91,219),(99,676),(115,224),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(378,237)]

def row280 : List (Nat × Nat) := [(22,819),(36,649),(52,760),(60,741),(67,891),(75,821),(83,909),(91,219),(99,676),(115,224),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(373,237)]

def row281 : List (Nat × Nat) := [(22,819),(36,649),(52,760),(60,682),(67,761),(75,851),(83,736),(91,219),(99,676),(115,224),(130,199),(146,9),(162,745),(178,685),(194,711),(210,410),(226,428),(257,701),(289,409),(321,907),(368,237)]

def row282 : List (Nat × Nat) := [(26,903),(41,855),(49,865),(56,807),(63,897),(70,118),(78,262),(85,512),(93,539),(100,147),(115,285),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(289,409),(321,907),(363,237)]

def row283 : List (Nat × Nat) := [(26,903),(41,855),(49,865),(56,807),(63,897),(70,118),(78,262),(85,512),(93,539),(100,147),(115,285),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(289,409),(321,907),(358,237)]

def row284 : List (Nat × Nat) := [(26,903),(41,855),(49,655),(56,750),(63,648),(70,856),(78,668),(85,512),(93,539),(100,147),(115,285),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,355),(304,529),(319,332),(334,1322),(350,1326),(353,551)]

def row285 : List (Nat × Nat) := [(26,903),(34,872),(41,779),(49,690),(56,23),(63,490),(70,278),(78,261),(85,164),(100,511),(115,383),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,355),(304,529),(319,332),(334,1322),(348,1326)]

def row286 : List (Nat × Nat) := [(26,903),(34,872),(41,779),(49,690),(56,23),(63,490),(70,278),(78,261),(85,164),(100,511),(115,383),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,355),(304,529),(319,332),(334,1324),(343,1328)]

def row287 : List (Nat × Nat) := [(26,903),(34,872),(41,779),(49,665),(56,23),(63,490),(70,278),(78,261),(85,164),(100,511),(115,383),(130,341),(146,168),(162,398),(178,457),(194,376),(210,174),(226,328),(242,616),(257,155),(288,355),(304,529),(319,332),(334,1324),(338,1328)]

def row288 : List (Nat × Nat) := [(21,770),(28,916),(41,796),(49,818),(56,827),(63,496),(70,518),(85,553),(100,627),(115,416),(122,1051),(130,1055),(138,1601),(146,1605),(154,1346),(162,1350),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1633),(257,1637),(288,309),(319,586),(333,69)]

def row289 : List (Nat × Nat) := [(21,770),(28,916),(41,796),(49,818),(56,827),(63,496),(70,518),(85,553),(100,627),(115,416),(122,1051),(130,1055),(138,1601),(146,1605),(154,1346),(162,1350),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1633),(257,1637),(288,309),(319,586),(328,69)]

def row290 : List (Nat × Nat) := [(21,836),(28,916),(41,796),(49,818),(56,827),(63,496),(70,518),(85,553),(100,627),(115,416),(122,1051),(130,1055),(138,1601),(146,1605),(154,1346),(162,1350),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1633),(257,1637),(288,309),(319,586),(323,69)]

def row291 : List (Nat × Nat) := [(28,393),(41,759),(56,104),(70,248),(85,366),(100,348),(115,416),(122,1053),(130,1057),(138,1603),(146,1607),(154,1348),(162,1352),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1635),(253,2120),(257,2122),(261,2070),(265,2072),(273,1387),(276,2152),(280,2154),(288,1792),(303,363),(318,307)]

def row292 : List (Nat × Nat) := [(28,393),(41,759),(56,104),(70,248),(85,366),(100,348),(115,416),(122,1053),(130,1057),(138,1603),(146,1607),(154,1348),(162,1352),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1635),(253,2121),(257,2123),(261,2071),(265,2073),(273,1387),(276,2153),(280,2155),(288,1792),(303,363),(313,307)]

def row293 : List (Nat × Nat) := [(28,393),(41,759),(56,104),(70,248),(85,366),(100,348),(115,416),(122,1053),(130,1057),(138,1603),(146,1607),(154,1348),(162,1352),(178,167),(194,320),(210,12),(226,92),(242,612),(249,1635),(253,2121),(257,2123),(261,2071),(265,2073),(273,1387),(276,2153),(280,2155),(288,1792),(303,363),(308,307)]

def row294 : List (Nat × Nat) := [(31,823),(44,910),(70,454),(85,626),(100,26),(107,1532),(115,1536),(130,601),(146,397),(154,1540),(162,1544),(178,435),(186,1096),(194,1100),(210,205),(218,1462),(226,1466),(234,1103),(242,1107),(257,140),(265,1385),(273,1389),(280,1790),(288,1794),(303,363)]

def row295 : List (Nat × Nat) := [(31,823),(44,910),(70,454),(85,626),(100,26),(107,1532),(115,1536),(130,601),(146,397),(154,1540),(162,1544),(178,435),(186,1096),(194,1100),(210,205),(218,1462),(226,1466),(234,1103),(242,1107),(257,140),(265,1385),(273,1389),(280,1790),(288,1794),(298,363)]

def row296 : List (Nat × Nat) := [(31,823),(44,910),(70,454),(85,626),(100,26),(107,1532),(115,1536),(130,601),(146,397),(154,1540),(162,1544),(178,435),(186,1096),(194,1100),(210,205),(218,1462),(226,1466),(234,1103),(242,1107),(257,140),(265,1385),(273,1389),(280,1790),(288,1794),(293,363)]

def row297 : List (Nat × Nat) := [(31,833),(44,910),(70,189),(85,626),(100,26),(107,1534),(115,1538),(130,289),(146,397),(154,1542),(162,1546),(178,435),(186,1098),(194,1102),(210,205),(218,1464),(226,1468),(234,1105),(242,1109),(257,140),(272,452),(286,602),(288,629)]

def row298 : List (Nat × Nat) := [(31,833),(44,910),(70,189),(85,626),(100,26),(107,1534),(115,1538),(130,289),(146,397),(154,1542),(162,1546),(178,435),(186,1098),(194,1102),(210,205),(218,1464),(226,1468),(234,1105),(242,1109),(257,140),(272,452),(283,602)]

def row299 : List (Nat × Nat) := [(31,833),(44,910),(70,189),(85,626),(100,26),(107,1534),(115,1538),(130,289),(146,397),(154,1542),(162,1546),(178,435),(186,1098),(194,1102),(210,205),(218,1464),(226,1468),(234,1105),(242,1109),(257,140),(272,452),(278,602)]

def row300 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1330),(162,1334),(178,419),(194,299),(210,45),(218,1043),(226,1047),(234,1705),(242,1709),(257,2),(272,452),(273,602)]

def row301 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1330),(162,1334),(178,419),(194,299),(210,45),(218,1043),(226,1047),(234,1705),(242,1709),(257,2),(268,452)]

def row302 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1332),(162,1336),(178,419),(194,299),(210,45),(218,1045),(226,1049),(234,1707),(242,1711),(257,2),(263,452)]

def row303 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1332),(162,1336),(178,419),(194,299),(210,45),(218,1045),(226,1049),(234,1707),(242,1711),(257,2),(258,541)]

def row304 : List (Nat × Nat) := [(44,584),(70,436),(85,283),(100,576),(115,105),(130,475),(146,30),(154,1332),(162,1336),(178,419),(194,299),(210,45),(218,1045),(226,1049),(234,1707),(242,1711),(253,2)]

def row305 : List (Nat × Nat) := [(28,1290),(36,1294),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1230),(123,1234),(130,946),(137,950),(144,1564),(152,1568),(159,1377),(167,1381),(174,1353),(182,1357),(189,1477),(197,1481),(204,1126),(212,1130),(227,217),(242,317),(248,98)]

def row306 : List (Nat × Nat) := [(28,1290),(36,1294),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1230),(123,1234),(130,946),(137,950),(144,1564),(152,1568),(159,1377),(167,1381),(174,1353),(182,1357),(189,1477),(197,1481),(204,1126),(212,1130),(227,217),(242,317),(243,98)]

def row307 : List (Nat × Nat) := [(28,1290),(36,1294),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1230),(123,1234),(130,946),(137,950),(144,1566),(152,1570),(159,1379),(167,1383),(174,1355),(182,1359),(189,1479),(197,1483),(204,1128),(212,1132),(227,217),(238,317)]

def row308 : List (Nat × Nat) := [(28,1292),(36,1296),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1232),(123,1236),(130,948),(137,952),(144,1566),(152,1570),(159,1379),(167,1383),(174,1355),(182,1359),(189,1479),(197,1483),(204,1128),(212,1132),(227,217),(233,317)]

def row309 : List (Nat × Nat) := [(28,1292),(36,1296),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1232),(123,1236),(130,948),(137,952),(144,1080),(152,1084),(159,1572),(167,1576),(174,1728),(182,1732),(189,984),(197,988),(212,260),(227,136),(228,184)]

def row310 : List (Nat × Nat) := [(28,1292),(36,1296),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1232),(123,1236),(130,948),(137,952),(144,1082),(152,1086),(159,1574),(167,1578),(174,1730),(182,1734),(189,986),(197,990),(212,260),(223,136)]

def row311 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(144,1082),(152,1086),(159,1574),(167,1578),(174,1730),(182,1734),(189,986),(197,990),(212,260),(218,136)]

def row312 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(144,1133),(152,1137),(159,1454),(167,1458),(182,315),(197,1),(213,239)]

def row313 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(144,1133),(152,1137),(159,1454),(167,1458),(182,315),(197,1),(208,239)]

def row314 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(144,1135),(152,1139),(159,1456),(167,1460),(182,315),(197,1),(203,239)]

def row315 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(144,1135),(152,1139),(159,1456),(167,1460),(182,315),(197,1),(198,239)]

def row316 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,619),(167,22),(182,298),(193,57)]

def row317 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(152,619),(167,22),(182,298),(188,57)]

def row318 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(152,619),(167,22),(182,298),(183,57)]

def row319 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(154,492),(171,78),(178,139)]

def row320 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(154,492),(171,78),(173,139)]

def row321 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(154,492),(168,78)]

def row322 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(154,492),(163,78)]

def row323 : List (Nat × Nat) := [(42,303),(54,107),(60,1035),(66,1039),(72,1579),(78,1583),(93,221),(108,431),(123,449),(137,573),(154,296),(158,177)]

def row324 : List (Nat × Nat) := [(42,303),(54,107),(60,1035),(66,1039),(72,1579),(78,1583),(93,221),(108,431),(123,449),(137,573),(153,296)]

def row325 : List (Nat × Nat) := [(42,303),(54,107),(60,1037),(66,1041),(72,1581),(78,1585),(93,221),(108,431),(123,449),(137,573),(148,296)]

def row326 : List (Nat × Nat) := [(42,303),(54,107),(60,1037),(66,1041),(72,1581),(78,1585),(93,221),(108,431),(123,449),(137,573),(143,157)]

def row327 : List (Nat × Nat) := [(42,303),(54,107),(60,1037),(66,1041),(72,1581),(78,1585),(93,221),(108,431),(123,449),(137,573),(138,157)]

def row328 : List (Nat × Nat) := [(60,367),(72,1399),(85,1403),(111,280),(133,450)]

def row329 : List (Nat × Nat) := [(60,367),(72,1399),(85,1403),(111,280),(128,450)]

def row330 : List (Nat × Nat) := [(60,367),(72,1399),(85,1403),(111,280),(123,450)]

def row331 : List (Nat × Nat) := [(60,367),(72,1401),(85,1405),(111,280),(118,450)]

def row332 : List (Nat × Nat) := [(60,367),(72,1401),(85,1405),(111,280),(113,450)]

def row333 : List (Nat × Nat) := [(60,367),(72,1401),(85,1405),(108,280)]

def row334 : List (Nat × Nat) := [(49,1391),(61,1395),(85,345),(103,342)]

def row335 : List (Nat × Nat) := [(49,1391),(61,1395),(85,345),(98,342)]

def row336 : List (Nat × Nat) := [(49,1391),(61,1395),(85,345),(93,342)]

def row337 : List (Nat × Nat) := [(49,1393),(61,1397),(85,345),(88,342)]

def row338 : List (Nat × Nat) := [(49,1393),(61,1397),(83,345)]

def row339 : List (Nat × Nat) := [(49,1393),(61,1397),(78,345)]

def row340 : List (Nat × Nat) := [(55,263),(69,344),(73,65)]

def row341 : List (Nat × Nat) := [(55,263),(68,344)]

def row342 : List (Nat × Nat) := [(55,263),(63,344)]

def row343 : List (Nat × Nat) := [(55,263),(58,344)]

def row344 : List (Nat × Nat) := [(53,263)]

def row345 : List (Nat × Nat) := [(48,263)]

def rowsT4 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 49 then (bif Nat.ble j 24 then (bif Nat.ble j 11 then (bif Nat.ble j 5 then (bif Nat.ble j 2 then (bif Nat.ble j 0 then row0 else (bif Nat.ble j 1 then row0 else row0)) else (bif Nat.ble j 3 then row0 else (bif Nat.ble j 4 then row0 else row0))) else (bif Nat.ble j 8 then (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)) else (bif Nat.ble j 9 then row0 else (bif Nat.ble j 10 then row0 else row0)))) else (bif Nat.ble j 17 then (bif Nat.ble j 14 then (bif Nat.ble j 12 then row267 else (bif Nat.ble j 13 then row268 else row269)) else (bif Nat.ble j 15 then row270 else (bif Nat.ble j 16 then row271 else row272))) else (bif Nat.ble j 20 then (bif Nat.ble j 18 then row273 else (bif Nat.ble j 19 then row274 else row275)) else (bif Nat.ble j 22 then (bif Nat.ble j 21 then row276 else row277) else (bif Nat.ble j 23 then row278 else row279))))) else (bif Nat.ble j 36 then (bif Nat.ble j 30 then (bif Nat.ble j 27 then (bif Nat.ble j 25 then row280 else (bif Nat.ble j 26 then row281 else row282)) else (bif Nat.ble j 28 then row283 else (bif Nat.ble j 29 then row284 else row285))) else (bif Nat.ble j 33 then (bif Nat.ble j 31 then row286 else (bif Nat.ble j 32 then row287 else row288)) else (bif Nat.ble j 34 then row289 else (bif Nat.ble j 35 then row290 else row291)))) else (bif Nat.ble j 42 then (bif Nat.ble j 39 then (bif Nat.ble j 37 then row292 else (bif Nat.ble j 38 then row293 else row294)) else (bif Nat.ble j 40 then row295 else (bif Nat.ble j 41 then row296 else row297))) else (bif Nat.ble j 45 then (bif Nat.ble j 43 then row298 else (bif Nat.ble j 44 then row299 else row300)) else (bif Nat.ble j 47 then (bif Nat.ble j 46 then row301 else row302) else (bif Nat.ble j 48 then row303 else row304)))))) else (bif Nat.ble j 74 then (bif Nat.ble j 61 then (bif Nat.ble j 55 then (bif Nat.ble j 52 then (bif Nat.ble j 50 then row305 else (bif Nat.ble j 51 then row306 else row307)) else (bif Nat.ble j 53 then row308 else (bif Nat.ble j 54 then row309 else row310))) else (bif Nat.ble j 58 then (bif Nat.ble j 56 then row311 else (bif Nat.ble j 57 then row312 else row313)) else (bif Nat.ble j 59 then row314 else (bif Nat.ble j 60 then row315 else row316)))) else (bif Nat.ble j 67 then (bif Nat.ble j 64 then (bif Nat.ble j 62 then row317 else (bif Nat.ble j 63 then row318 else row319)) else (bif Nat.ble j 65 then row320 else (bif Nat.ble j 66 then row321 else row322))) else (bif Nat.ble j 70 then (bif Nat.ble j 68 then row323 else (bif Nat.ble j 69 then row324 else row325)) else (bif Nat.ble j 72 then (bif Nat.ble j 71 then row326 else row327) else (bif Nat.ble j 73 then row328 else row329))))) else (bif Nat.ble j 86 then (bif Nat.ble j 80 then (bif Nat.ble j 77 then (bif Nat.ble j 75 then row330 else (bif Nat.ble j 76 then row331 else row332)) else (bif Nat.ble j 78 then row333 else (bif Nat.ble j 79 then row334 else row335))) else (bif Nat.ble j 83 then (bif Nat.ble j 81 then row336 else (bif Nat.ble j 82 then row337 else row338)) else (bif Nat.ble j 84 then row339 else (bif Nat.ble j 85 then row340 else row341)))) else (bif Nat.ble j 92 then (bif Nat.ble j 89 then (bif Nat.ble j 87 then row342 else (bif Nat.ble j 88 then row343 else row344)) else (bif Nat.ble j 90 then row345 else (bif Nat.ble j 91 then row0 else row0))) else (bif Nat.ble j 95 then (bif Nat.ble j 93 then row0 else (bif Nat.ble j 94 then row0 else row0)) else (bif Nat.ble j 97 then (bif Nat.ble j 96 then row0 else row0) else (bif Nat.ble j 98 then row0 else row0)))))))

def row346 : List (Nat × Nat) := [(20,828),(28,1852),(36,1854),(52,691),(59,1864),(67,1867),(83,850),(99,735),(115,839),(130,799),(162,747),(194,804),(226,875),(257,642),(321,842),(384,729),(414,840)]

def row347 : List (Nat × Nat) := [(20,828),(28,1853),(36,1855),(52,691),(59,1864),(67,1867),(83,850),(99,735),(115,839),(130,799),(162,747),(194,804),(226,875),(257,642),(289,830),(321,849),(353,39),(384,809),(409,895)]

def row348 : List (Nat × Nat) := [(20,828),(28,1853),(36,1855),(52,691),(59,1864),(67,1867),(83,850),(99,735),(115,839),(130,799),(162,747),(194,804),(226,875),(257,642),(289,830),(321,849),(353,39),(384,809),(404,895)]

def row349 : List (Nat × Nat) := [(20,847),(36,717),(52,666),(59,1865),(67,1868),(83,908),(99,720),(115,728),(130,799),(162,747),(194,804),(226,875),(257,642),(289,830),(321,849),(353,39),(384,809),(399,895)]

def row350 : List (Nat × Nat) := [(20,847),(36,717),(52,666),(59,1865),(67,1868),(83,908),(99,720),(115,728),(130,799),(162,747),(194,804),(226,875),(257,642),(289,830),(321,849),(353,39),(384,809),(394,895)]

def row351 : List (Nat × Nat) := [(20,847),(36,717),(52,666),(59,1865),(67,1868),(83,908),(99,720),(115,728),(130,799),(162,747),(194,804),(226,875),(257,642),(289,830),(321,849),(353,39),(384,809),(389,895)]

def row352 : List (Nat × Nat) := [(14,1856),(21,1860),(36,873),(52,707),(67,874),(83,710),(99,643),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,830),(321,849),(353,39),(384,809)]

def row353 : List (Nat × Nat) := [(14,1856),(21,1860),(36,873),(52,707),(67,874),(83,710),(99,643),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,830),(321,849),(353,39),(379,809)]

def row354 : List (Nat × Nat) := [(14,1856),(21,1860),(36,873),(52,707),(67,874),(83,710),(99,643),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,409),(321,907),(353,39),(374,809)]

def row355 : List (Nat × Nat) := [(14,1858),(21,1862),(36,873),(52,699),(60,667),(67,866),(83,702),(99,792),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,409),(321,907),(353,39),(369,809)]

def row356 : List (Nat × Nat) := [(14,1858),(21,1862),(36,873),(52,699),(60,667),(67,866),(83,702),(99,792),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,409),(321,907),(353,39),(364,809)]

def row357 : List (Nat × Nat) := [(14,1858),(21,1862),(36,873),(52,699),(60,667),(67,866),(83,702),(99,792),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,409),(321,907),(353,39),(359,809)]

def row358 : List (Nat × Nat) := [(25,749),(40,787),(48,846),(55,904),(63,734),(70,716),(85,772),(100,867),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(289,409),(321,907),(353,39),(354,809)]

def row359 : List (Nat × Nat) := [(25,749),(40,787),(48,846),(55,904),(63,734),(70,716),(85,772),(100,867),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(289,409),(321,907),(349,39)]

def row360 : List (Nat × Nat) := [(25,749),(40,787),(48,846),(55,904),(63,734),(70,716),(85,772),(100,867),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(332,408),(344,706)]

def row361 : List (Nat × Nat) := [(25,689),(40,896),(55,705),(70,880),(85,838),(100,658),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(332,408),(339,706)]

def row362 : List (Nat × Nat) := [(25,689),(40,896),(55,705),(70,880),(85,838),(100,658),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(332,408),(334,706)]

def row363 : List (Nat × Nat) := [(25,689),(40,896),(55,705),(70,880),(85,838),(100,658),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(329,408)]

def row364 : List (Nat × Nat) := [(27,740),(40,622),(55,889),(70,698),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(288,309),(319,586),(324,408)]

def row365 : List (Nat × Nat) := [(27,740),(40,622),(55,889),(70,698),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(288,309),(319,586)]

def row366 : List (Nat × Nat) := [(27,740),(40,622),(55,889),(70,698),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(288,309),(314,586)]

def row367 : List (Nat × Nat) := [(27,680),(40,622),(55,673),(70,638),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(265,1384),(273,1388),(280,1789),(288,1793),(303,363),(309,307)]

def row368 : List (Nat × Nat) := [(27,680),(40,622),(55,673),(70,638),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(265,1384),(273,1388),(280,1789),(288,1793),(303,363),(304,307)]

def row369 : List (Nat × Nat) := [(27,680),(40,622),(55,673),(70,638),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(265,1384),(273,1388),(280,1789),(288,1793),(299,363)]

def row370 : List (Nat × Nat) := [(30,730),(43,852),(70,357),(85,220),(100,123),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1624),(210,1628),(218,1507),(226,1511),(230,2058),(234,2060),(242,1301),(245,2038),(249,2040),(257,1212),(265,1386),(273,1390),(280,1791),(288,1795),(294,363)]

def row371 : List (Nat × Nat) := [(30,730),(43,852),(70,357),(85,220),(100,123),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1624),(210,1628),(218,1507),(226,1511),(230,2059),(234,2061),(242,1301),(245,2039),(249,2041),(257,1212),(265,1386),(273,1390),(280,1791),(288,1795),(289,363)]

def row372 : List (Nat × Nat) := [(30,730),(43,852),(70,357),(85,220),(100,123),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1624),(210,1628),(218,1507),(226,1511),(230,2059),(234,2061),(242,1301),(245,2039),(249,2041),(257,1212),(265,1386),(273,1390),(280,1791),(284,1795)]

def row373 : List (Nat × Nat) := [(30,921),(43,852),(70,357),(85,220),(100,193),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1626),(210,1630),(218,1509),(226,1513),(234,1299),(242,1303),(249,1210),(257,1214),(279,377)]

def row374 : List (Nat × Nat) := [(30,921),(43,852),(70,357),(85,220),(100,193),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1626),(210,1630),(218,1509),(226,1513),(234,1299),(242,1303),(249,1210),(257,1214),(274,377)]

def row375 : List (Nat × Nat) := [(30,921),(43,852),(70,357),(85,220),(100,193),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1626),(210,1630),(218,1509),(226,1513),(234,1299),(242,1303),(249,1210),(257,1214),(269,377)]

def row376 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(257,25),(264,377)]

def row377 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(257,25),(259,377)]

def row378 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(254,25)]

def row379 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(249,148)]

def row380 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(244,148)]

def row381 : List (Nat × Nat) := [(28,1291),(36,1295),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1231),(123,1235),(130,947),(137,951),(152,218),(167,77),(182,412),(197,159),(218,378),(229,158),(239,396)]

def row382 : List (Nat × Nat) := [(28,1291),(36,1295),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1231),(123,1235),(130,947),(137,951),(152,218),(167,77),(182,412),(197,159),(218,378),(229,158),(234,396)]

def row383 : List (Nat × Nat) := [(28,1291),(36,1295),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1231),(123,1235),(130,947),(137,951),(152,218),(167,77),(182,412),(197,159),(218,378),(229,158)]

def row384 : List (Nat × Nat) := [(28,1293),(36,1297),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1233),(123,1237),(130,949),(137,953),(152,218),(167,77),(182,412),(197,159),(218,378),(224,67)]

def row385 : List (Nat × Nat) := [(28,1293),(36,1297),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1233),(123,1237),(130,949),(137,953),(152,240),(167,359),(182,138),(197,59),(208,257),(218,338),(219,67)]

def row386 : List (Nat × Nat) := [(28,1293),(36,1297),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1233),(123,1237),(130,949),(137,953),(152,240),(167,359),(182,138),(197,59),(208,257),(214,338)]

def row387 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,240),(167,359),(182,138),(197,59),(208,257),(209,338)]

def row388 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(182,430),(197,215),(204,239)]

def row389 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(182,430),(197,215),(199,239)]

def row390 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(182,430),(194,215)]

def row391 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(182,430),(189,215)]

def row392 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,42),(167,472),(184,411)]

def row393 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(152,42),(167,472),(179,411)]

def row394 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(152,42),(167,472),(174,411)]

def row395 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(153,316),(169,429)]

def row396 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(153,316),(164,429)]

def row397 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(153,316),(159,429)]

def row398 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(153,316),(154,429)]

def row399 : List (Nat × Nat) := [(42,303),(54,107),(60,1036),(66,1040),(72,1580),(78,1584),(93,221),(108,431),(123,449),(137,573),(149,453)]

def row400 : List (Nat × Nat) := [(42,303),(54,107),(60,1036),(66,1040),(72,1580),(78,1584),(93,221),(108,431),(123,449),(137,573),(144,453)]

def row401 : List (Nat × Nat) := [(42,303),(54,107),(60,1038),(66,1042),(72,1582),(75,2096),(78,2100),(93,221),(108,431),(123,449),(137,573),(139,453)]

def row402 : List (Nat × Nat) := [(42,303),(54,107),(60,1038),(66,1042),(72,1582),(75,2098),(78,2102),(93,221),(108,431),(123,449),(134,573)]

def row403 : List (Nat × Nat) := [(42,303),(54,107),(60,1038),(66,1042),(72,1582),(75,2098),(78,2102),(93,221),(108,431),(123,449),(129,573)]

def row404 : List (Nat × Nat) := [(59,415),(72,1616),(85,1620),(105,61),(124,334)]

def row405 : List (Nat × Nat) := [(59,415),(72,1616),(85,1620),(105,61),(119,334)]

def row406 : List (Nat × Nat) := [(59,415),(72,1616),(85,1620),(105,61),(114,334)]

def row407 : List (Nat × Nat) := [(59,415),(72,1618),(85,1622),(105,61),(109,334)]

def row408 : List (Nat × Nat) := [(59,415),(72,1618),(85,1622),(104,319)]

def row409 : List (Nat × Nat) := [(59,415),(72,1618),(85,1622),(99,319)]

def row410 : List (Nat × Nat) := [(60,200),(85,264),(94,319)]

def row411 : List (Nat × Nat) := [(60,200),(85,264),(89,319)]

def row412 : List (Nat × Nat) := [(60,200),(84,264)]

def row413 : List (Nat × Nat) := [(60,200),(79,264)]

def row414 : List (Nat × Nat) := [(60,200),(74,264)]

def row415 : List (Nat × Nat) := [(60,200),(69,264)]

def row416 : List (Nat × Nat) := [(51,489),(64,606)]

def row417 : List (Nat × Nat) := [(51,489),(59,606)]

def row418 : List (Nat × Nat) := [(51,489),(54,606)]

def row419 : List (Nat × Nat) := [(49,489)]

def row420 : List (Nat × Nat) := [(44,489)]

def rowsT5 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 48 then (bif Nat.ble j 23 then (bif Nat.ble j 11 then (bif Nat.ble j 5 then (bif Nat.ble j 2 then (bif Nat.ble j 0 then row0 else (bif Nat.ble j 1 then row0 else row0)) else (bif Nat.ble j 3 then row0 else (bif Nat.ble j 4 then row0 else row0))) else (bif Nat.ble j 8 then (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)) else (bif Nat.ble j 9 then row0 else (bif Nat.ble j 10 then row0 else row0)))) else (bif Nat.ble j 17 then (bif Nat.ble j 14 then (bif Nat.ble j 12 then row0 else (bif Nat.ble j 13 then row0 else row0)) else (bif Nat.ble j 15 then row346 else (bif Nat.ble j 16 then row347 else row348))) else (bif Nat.ble j 20 then (bif Nat.ble j 18 then row349 else (bif Nat.ble j 19 then row350 else row351)) else (bif Nat.ble j 21 then row352 else (bif Nat.ble j 22 then row353 else row354))))) else (bif Nat.ble j 35 then (bif Nat.ble j 29 then (bif Nat.ble j 26 then (bif Nat.ble j 24 then row355 else (bif Nat.ble j 25 then row356 else row357)) else (bif Nat.ble j 27 then row358 else (bif Nat.ble j 28 then row359 else row360))) else (bif Nat.ble j 32 then (bif Nat.ble j 30 then row361 else (bif Nat.ble j 31 then row362 else row363)) else (bif Nat.ble j 33 then row364 else (bif Nat.ble j 34 then row365 else row366)))) else (bif Nat.ble j 41 then (bif Nat.ble j 38 then (bif Nat.ble j 36 then row367 else (bif Nat.ble j 37 then row368 else row369)) else (bif Nat.ble j 39 then row370 else (bif Nat.ble j 40 then row371 else row372))) else (bif Nat.ble j 44 then (bif Nat.ble j 42 then row373 else (bif Nat.ble j 43 then row374 else row375)) else (bif Nat.ble j 46 then (bif Nat.ble j 45 then row376 else row377) else (bif Nat.ble j 47 then row378 else row379)))))) else (bif Nat.ble j 72 then (bif Nat.ble j 60 then (bif Nat.ble j 54 then (bif Nat.ble j 51 then (bif Nat.ble j 49 then row380 else (bif Nat.ble j 50 then row381 else row382)) else (bif Nat.ble j 52 then row383 else (bif Nat.ble j 53 then row384 else row385))) else (bif Nat.ble j 57 then (bif Nat.ble j 55 then row386 else (bif Nat.ble j 56 then row387 else row388)) else (bif Nat.ble j 58 then row389 else (bif Nat.ble j 59 then row390 else row391)))) else (bif Nat.ble j 66 then (bif Nat.ble j 63 then (bif Nat.ble j 61 then row392 else (bif Nat.ble j 62 then row393 else row394)) else (bif Nat.ble j 64 then row395 else (bif Nat.ble j 65 then row396 else row397))) else (bif Nat.ble j 69 then (bif Nat.ble j 67 then row398 else (bif Nat.ble j 68 then row399 else row400)) else (bif Nat.ble j 70 then row401 else (bif Nat.ble j 71 then row402 else row403))))) else (bif Nat.ble j 84 then (bif Nat.ble j 78 then (bif Nat.ble j 75 then (bif Nat.ble j 73 then row404 else (bif Nat.ble j 74 then row405 else row406)) else (bif Nat.ble j 76 then row407 else (bif Nat.ble j 77 then row408 else row409))) else (bif Nat.ble j 81 then (bif Nat.ble j 79 then row410 else (bif Nat.ble j 80 then row411 else row412)) else (bif Nat.ble j 82 then row413 else (bif Nat.ble j 83 then row414 else row415)))) else (bif Nat.ble j 90 then (bif Nat.ble j 87 then (bif Nat.ble j 85 then row416 else (bif Nat.ble j 86 then row417 else row418)) else (bif Nat.ble j 88 then row419 else (bif Nat.ble j 89 then row420 else row0))) else (bif Nat.ble j 93 then (bif Nat.ble j 91 then row0 else (bif Nat.ble j 92 then row0 else row0)) else (bif Nat.ble j 95 then (bif Nat.ble j 94 then row0 else row0) else (bif Nat.ble j 96 then row0 else row0)))))))

def row421 : List (Nat × Nat) := [(20,847),(36,717),(52,666),(59,1866),(67,1869),(83,908),(99,720),(115,728),(130,799),(162,747),(194,804),(226,875),(257,642),(289,755),(321,870),(353,39),(384,809),(390,895)]

def row422 : List (Nat × Nat) := [(20,847),(36,717),(52,666),(59,1866),(67,1869),(83,908),(99,720),(115,728),(130,799),(162,747),(194,804),(226,875),(257,642),(289,755),(321,870),(353,39),(384,809),(385,895)]

def row423 : List (Nat × Nat) := [(20,847),(36,717),(52,666),(59,1866),(67,1869),(83,908),(99,720),(115,728),(130,799),(162,747),(194,804),(226,875),(257,642),(289,755),(321,870),(353,39),(380,809)]

def row424 : List (Nat × Nat) := [(14,1857),(21,1861),(36,873),(52,707),(67,874),(83,710),(99,643),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,755),(321,870),(353,39),(375,809)]

def row425 : List (Nat × Nat) := [(14,1857),(21,1861),(36,873),(52,707),(67,874),(83,710),(99,643),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,755),(321,870),(353,39),(370,809)]

def row426 : List (Nat × Nat) := [(14,1857),(21,1861),(36,873),(52,707),(67,874),(83,710),(99,643),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,755),(321,870),(353,39),(365,809)]

def row427 : List (Nat × Nat) := [(14,1859),(21,1863),(36,873),(52,699),(60,667),(67,866),(83,702),(99,792),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,696),(321,488),(353,39),(360,809)]

def row428 : List (Nat × Nat) := [(14,1859),(21,1863),(36,873),(52,699),(60,667),(67,866),(83,702),(99,792),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,696),(321,488),(353,39),(355,809)]

def row429 : List (Nat × Nat) := [(14,1859),(21,1863),(36,873),(52,699),(60,667),(67,866),(83,702),(99,792),(115,579),(130,742),(146,713),(162,912),(178,913),(194,902),(226,782),(257,791),(289,696),(321,488),(350,39)]

def row430 : List (Nat × Nat) := [(25,749),(40,787),(48,846),(55,904),(63,734),(70,716),(85,772),(100,867),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(289,696),(321,488),(345,39)]

def row431 : List (Nat × Nat) := [(25,749),(40,787),(48,846),(55,904),(63,734),(70,716),(85,772),(100,867),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(289,696),(321,488),(340,39)]

def row432 : List (Nat × Nat) := [(25,749),(40,787),(48,846),(55,904),(63,734),(70,716),(85,772),(100,867),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(332,408),(335,706)]

def row433 : List (Nat × Nat) := [(25,689),(40,896),(55,705),(70,880),(85,838),(100,658),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(330,408)]

def row434 : List (Nat × Nat) := [(25,689),(40,896),(55,705),(70,880),(85,838),(100,658),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(325,408)]

def row435 : List (Nat × Nat) := [(25,689),(40,896),(55,705),(70,880),(85,838),(100,658),(115,563),(130,422),(146,85),(162,266),(178,569),(194,17),(210,801),(226,214),(242,116),(257,176),(288,355),(304,529),(319,332),(320,408)]

def row436 : List (Nat × Nat) := [(27,740),(40,622),(55,889),(70,698),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(288,309),(315,586)]

def row437 : List (Nat × Nat) := [(27,740),(40,622),(55,889),(70,698),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(288,309),(310,586)]

def row438 : List (Nat × Nat) := [(27,740),(40,622),(55,889),(70,698),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(288,309),(305,586)]

def row439 : List (Nat × Nat) := [(27,680),(40,622),(55,673),(70,638),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(265,1384),(273,1388),(280,1789),(288,1793),(300,363)]

def row440 : List (Nat × Nat) := [(27,680),(40,622),(55,673),(70,638),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(265,1384),(273,1388),(280,1789),(288,1793),(295,363)]

def row441 : List (Nat × Nat) := [(27,680),(40,622),(55,673),(70,638),(85,624),(100,279),(115,534),(130,509),(146,229),(162,207),(178,581),(194,462),(210,464),(226,172),(242,110),(257,126),(265,1384),(273,1388),(280,1789),(288,1793),(290,363)]

def row442 : List (Nat × Nat) := [(30,730),(43,852),(70,357),(85,220),(100,123),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1625),(210,1629),(218,1508),(226,1512),(234,1298),(242,1302),(249,1209),(257,1213),(265,1386),(273,1390),(280,1791),(285,1795)]

def row443 : List (Nat × Nat) := [(30,730),(43,852),(70,357),(85,220),(100,123),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1625),(210,1629),(218,1508),(226,1512),(234,1298),(242,1302),(249,1209),(257,1213),(265,1386),(273,1390),(280,1791)]

def row444 : List (Nat × Nat) := [(30,730),(43,852),(70,357),(85,220),(100,123),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1625),(210,1629),(218,1508),(226,1512),(234,1298),(242,1302),(249,1209),(257,1213),(265,1386),(273,1390),(275,1791)]

def row445 : List (Nat × Nat) := [(30,921),(43,852),(70,357),(85,220),(100,193),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1627),(210,1631),(218,1510),(226,1514),(234,1300),(242,1304),(249,1211),(257,1215),(270,377)]

def row446 : List (Nat × Nat) := [(30,921),(43,852),(70,357),(85,220),(100,193),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1627),(210,1631),(218,1510),(226,1514),(234,1300),(242,1304),(249,1211),(257,1215),(265,377)]

def row447 : List (Nat × Nat) := [(30,921),(43,852),(70,357),(85,220),(100,193),(115,439),(130,166),(146,162),(162,559),(178,421),(194,399),(202,1627),(210,1631),(218,1510),(226,1514),(234,1300),(242,1304),(249,1211),(257,1215),(260,377)]

def row448 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(255,25)]

def row449 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(250,25)]

def row450 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(242,533),(245,25)]

def row451 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(240,533)]

def row452 : List (Nat × Nat) := [(43,90),(70,242),(85,130),(100,249),(115,300),(130,86),(146,515),(162,145),(178,537),(194,535),(210,620),(226,491),(235,533)]

def row453 : List (Nat × Nat) := [(28,1291),(36,1295),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1231),(123,1235),(130,947),(137,951),(152,218),(167,77),(182,412),(197,159),(218,378),(229,158),(230,396)]

def row454 : List (Nat × Nat) := [(28,1291),(36,1295),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1231),(123,1235),(130,947),(137,951),(152,218),(167,77),(182,412),(197,159),(218,378),(225,158)]

def row455 : List (Nat × Nat) := [(28,1291),(36,1295),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1231),(123,1235),(130,947),(137,951),(152,218),(167,77),(182,412),(197,159),(218,378),(220,158)]

def row456 : List (Nat × Nat) := [(28,1293),(36,1297),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1233),(123,1237),(130,949),(137,953),(152,218),(167,77),(182,412),(197,159),(215,378)]

def row457 : List (Nat × Nat) := [(28,1293),(36,1297),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1233),(123,1237),(130,949),(137,953),(152,240),(167,359),(182,138),(197,59),(208,257),(210,338)]

def row458 : List (Nat × Nat) := [(28,1293),(36,1297),(50,265),(64,60),(78,31),(93,120),(108,6),(115,1233),(123,1237),(130,949),(137,953),(152,240),(167,359),(182,138),(197,59),(205,257)]

def row459 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,240),(167,359),(182,138),(197,59),(200,257)]

def row460 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(182,430),(195,215)]

def row461 : List (Nat × Nat) := [(50,351),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(182,430),(190,215)]

def row462 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(182,430),(185,215)]

def row463 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,58),(167,178),(180,430)]

def row464 : List (Nat × Nat) := [(50,520),(64,368),(78,371),(93,103),(108,340),(123,179),(137,297),(152,42),(167,472),(175,411)]

def row465 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(152,42),(167,472),(170,411)]

def row466 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(152,42),(165,472)]

def row467 : List (Nat × Nat) := [(53,29),(78,628),(93,364),(108,339),(123,470),(137,575),(153,316),(160,429)]

def row468 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(153,316),(155,429)]

def row469 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(150,316)]

def row470 : List (Nat × Nat) := [(53,250),(78,387),(93,364),(108,339),(123,470),(137,598),(145,316)]

def row471 : List (Nat × Nat) := [(42,303),(54,107),(60,1036),(66,1040),(72,1580),(78,1584),(93,221),(108,431),(123,449),(137,573),(140,453)]

def row472 : List (Nat × Nat) := [(42,303),(54,107),(60,1036),(66,1040),(72,1580),(78,1584),(93,221),(108,431),(123,449),(135,573)]

def row473 : List (Nat × Nat) := [(42,303),(54,107),(60,1038),(66,1042),(72,1582),(75,2097),(78,2101),(93,221),(108,431),(123,449),(130,573)]

def row474 : List (Nat × Nat) := [(42,303),(54,107),(60,1038),(66,1042),(72,1582),(75,2099),(78,2103),(93,221),(108,431),(123,449),(125,573)]

def row475 : List (Nat × Nat) := [(42,303),(54,107),(60,1038),(66,1042),(72,1582),(75,2099),(78,2103),(93,221),(108,431),(120,449)]

def row476 : List (Nat × Nat) := [(59,415),(72,1617),(85,1621),(105,61),(115,334)]

def row477 : List (Nat × Nat) := [(59,415),(72,1617),(85,1621),(105,61),(110,334)]

def row478 : List (Nat × Nat) := [(59,415),(72,1617),(85,1621),(105,61)]

def row479 : List (Nat × Nat) := [(59,415),(72,1619),(85,1623),(100,61)]

def row480 : List (Nat × Nat) := [(59,415),(72,1619),(85,1623),(95,319)]

def row481 : List (Nat × Nat) := [(59,415),(72,1619),(85,1623),(90,319)]

def row482 : List (Nat × Nat) := [(60,200),(85,264)]

def row483 : List (Nat × Nat) := [(60,200),(80,264)]

def row484 : List (Nat × Nat) := [(60,200),(75,264)]

def row485 : List (Nat × Nat) := [(60,200),(70,264)]

def row486 : List (Nat × Nat) := [(60,200),(65,264)]

def row487 : List (Nat × Nat) := [(60,200)]

def row488 : List (Nat × Nat) := [(51,489),(55,606)]

def row489 : List (Nat × Nat) := [(50,489)]

def row490 : List (Nat × Nat) := [(45,489)]

def rowsT6 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 47 then (bif Nat.ble j 23 then (bif Nat.ble j 11 then (bif Nat.ble j 5 then (bif Nat.ble j 2 then (bif Nat.ble j 0 then row0 else (bif Nat.ble j 1 then row0 else row0)) else (bif Nat.ble j 3 then row0 else (bif Nat.ble j 4 then row0 else row0))) else (bif Nat.ble j 8 then (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)) else (bif Nat.ble j 9 then row0 else (bif Nat.ble j 10 then row0 else row0)))) else (bif Nat.ble j 17 then (bif Nat.ble j 14 then (bif Nat.ble j 12 then row0 else (bif Nat.ble j 13 then row0 else row0)) else (bif Nat.ble j 15 then row0 else (bif Nat.ble j 16 then row0 else row0))) else (bif Nat.ble j 20 then (bif Nat.ble j 18 then row421 else (bif Nat.ble j 19 then row422 else row423)) else (bif Nat.ble j 21 then row424 else (bif Nat.ble j 22 then row425 else row426))))) else (bif Nat.ble j 35 then (bif Nat.ble j 29 then (bif Nat.ble j 26 then (bif Nat.ble j 24 then row427 else (bif Nat.ble j 25 then row428 else row429)) else (bif Nat.ble j 27 then row430 else (bif Nat.ble j 28 then row431 else row432))) else (bif Nat.ble j 32 then (bif Nat.ble j 30 then row433 else (bif Nat.ble j 31 then row434 else row435)) else (bif Nat.ble j 33 then row436 else (bif Nat.ble j 34 then row437 else row438)))) else (bif Nat.ble j 41 then (bif Nat.ble j 38 then (bif Nat.ble j 36 then row439 else (bif Nat.ble j 37 then row440 else row441)) else (bif Nat.ble j 39 then row442 else (bif Nat.ble j 40 then row443 else row444))) else (bif Nat.ble j 44 then (bif Nat.ble j 42 then row445 else (bif Nat.ble j 43 then row446 else row447)) else (bif Nat.ble j 45 then row448 else (bif Nat.ble j 46 then row449 else row450)))))) else (bif Nat.ble j 71 then (bif Nat.ble j 59 then (bif Nat.ble j 53 then (bif Nat.ble j 50 then (bif Nat.ble j 48 then row451 else (bif Nat.ble j 49 then row452 else row453)) else (bif Nat.ble j 51 then row454 else (bif Nat.ble j 52 then row455 else row456))) else (bif Nat.ble j 56 then (bif Nat.ble j 54 then row457 else (bif Nat.ble j 55 then row458 else row459)) else (bif Nat.ble j 57 then row460 else (bif Nat.ble j 58 then row461 else row462)))) else (bif Nat.ble j 65 then (bif Nat.ble j 62 then (bif Nat.ble j 60 then row463 else (bif Nat.ble j 61 then row464 else row465)) else (bif Nat.ble j 63 then row466 else (bif Nat.ble j 64 then row467 else row468))) else (bif Nat.ble j 68 then (bif Nat.ble j 66 then row469 else (bif Nat.ble j 67 then row470 else row471)) else (bif Nat.ble j 69 then row472 else (bif Nat.ble j 70 then row473 else row474))))) else (bif Nat.ble j 83 then (bif Nat.ble j 77 then (bif Nat.ble j 74 then (bif Nat.ble j 72 then row475 else (bif Nat.ble j 73 then row476 else row477)) else (bif Nat.ble j 75 then row478 else (bif Nat.ble j 76 then row479 else row480))) else (bif Nat.ble j 80 then (bif Nat.ble j 78 then row481 else (bif Nat.ble j 79 then row482 else row483)) else (bif Nat.ble j 81 then row484 else (bif Nat.ble j 82 then row485 else row486)))) else (bif Nat.ble j 89 then (bif Nat.ble j 86 then (bif Nat.ble j 84 then row487 else (bif Nat.ble j 85 then row488 else row489)) else (bif Nat.ble j 87 then row490 else (bif Nat.ble j 88 then row0 else row0))) else (bif Nat.ble j 92 then (bif Nat.ble j 90 then row0 else (bif Nat.ble j 91 then row0 else row0)) else (bif Nat.ble j 94 then (bif Nat.ble j 93 then row0 else row0) else (bif Nat.ble j 95 then row0 else row0)))))))

def row491 : List (Nat × Nat) := [(21,681),(36,873),(52,837),(67,808),(83,892),(99,659),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,755),(321,870),(353,39),(366,809)]

def row492 : List (Nat × Nat) := [(21,681),(36,873),(52,837),(67,808),(83,892),(99,659),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,755),(321,870),(353,39),(361,809)]

def row493 : List (Nat × Nat) := [(21,681),(36,873),(52,837),(67,808),(83,892),(99,659),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,755),(321,870),(353,39),(356,809)]

def row494 : List (Nat × Nat) := [(21,681),(36,873),(52,726),(67,751),(83,675),(99,773),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,696),(321,488),(351,39)]

def row495 : List (Nat × Nat) := [(21,681),(36,873),(52,726),(67,751),(83,675),(99,773),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,696),(321,488),(346,39)]

def row496 : List (Nat × Nat) := [(21,681),(36,873),(52,726),(67,751),(83,675),(99,773),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,696),(321,488),(341,39)]

def row497 : List (Nat × Nat) := [(25,664),(40,826),(55,835),(70,647),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(289,696),(321,488),(336,39)]

def row498 : List (Nat × Nat) := [(25,664),(40,826),(55,835),(70,647),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(289,696),(321,488),(331,39)]

def row499 : List (Nat × Nat) := [(25,664),(40,826),(55,835),(70,647),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(304,447),(319,56),(326,408)]

def row500 : List (Nat × Nat) := [(25,864),(40,826),(55,724),(70,806),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(304,447),(319,56),(321,408)]

def row501 : List (Nat × Nat) := [(25,864),(40,826),(55,724),(70,806),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(304,447),(316,56)]

def row502 : List (Nat × Nat) := [(25,864),(40,826),(55,724),(70,806),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(304,447),(311,56)]

def row503 : List (Nat × Nat) := [(26,654),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(288,53),(306,465)]

def row504 : List (Nat × Nat) := [(26,654),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(288,53),(301,465)]

def row505 : List (Nat × Nat) := [(26,654),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(288,53),(296,465)]

def row506 : List (Nat × Nat) := [(26,769),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(273,321),(288,230),(291,465)]

def row507 : List (Nat × Nat) := [(26,769),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(273,321),(286,230)]

def row508 : List (Nat × Nat) := [(26,769),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(273,321),(281,230)]

def row509 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,187),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(257,143),(273,321),(276,230)]

def row510 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,187),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(257,143),(271,321)]

def row511 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,187),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(257,143),(266,321)]

def row512 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,783),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(257,143),(261,377)]

def row513 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,783),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(256,143)]

def row514 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,783),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(251,143)]

def row515 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161),(242,513),(246,25)]

def row516 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161),(241,513)]

def row517 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161),(236,513)]

def row518 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161),(231,513)]

def row519 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161)]

def row520 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361),(218,531),(221,158)]

def row521 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361),(216,531)]

def row522 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361),(211,531)]

def row523 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361),(206,531)]

def row524 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,240),(167,395),(182,621),(197,137),(201,257)]

def row525 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,240),(167,395),(182,621),(196,137)]

def row526 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(152,240),(167,395),(182,621),(191,137)]

def row527 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(152,241),(167,471),(182,160),(186,632)]

def row528 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(152,241),(167,471),(181,160)]

def row529 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(152,241),(167,471),(176,625)]

def row530 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(152,241),(167,471),(171,625)]

def row531 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(152,379),(166,532)]

def row532 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(152,379),(161,532)]

def row533 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(152,379),(156,532)]

def row534 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(151,358)]

def row535 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100),(137,618),(146,358)]

def row536 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100),(137,618),(141,358)]

def row537 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100),(136,618)]

def row538 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(120,595),(131,243)]

def row539 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(120,595),(126,243)]

def row540 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(120,595),(121,243)]

def row541 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(116,595)]

def row542 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(111,595)]

def row543 : List (Nat × Nat) := [(59,201),(85,455),(105,557),(106,334)]

def row544 : List (Nat × Nat) := [(59,201),(85,455),(101,557)]

def row545 : List (Nat × Nat) := [(59,201),(85,455),(96,557)]

def row546 : List (Nat × Nat) := [(59,201),(85,455),(91,557)]

def row547 : List (Nat × Nat) := [(59,201),(85,455),(86,319)]

def row548 : List (Nat × Nat) := [(59,201),(81,455)]

def row549 : List (Nat × Nat) := [(60,259),(76,125)]

def row550 : List (Nat × Nat) := [(60,259),(71,125)]

def row551 : List (Nat × Nat) := [(60,259),(66,125)]

def row552 : List (Nat × Nat) := [(60,259),(61,125)]

def row553 : List (Nat × Nat) := [(56,259)]

def row554 : List (Nat × Nat) := [(51,259)]

def row555 : List (Nat × Nat) := [(46,489)]

def row556 : List (Nat × Nat) := [(41,489)]

def rowsT7 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 46 then (bif Nat.ble j 22 then (bif Nat.ble j 10 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 7 then (bif Nat.ble j 5 then row0 else (bif Nat.ble j 6 then row0 else row0)) else (bif Nat.ble j 8 then row0 else (bif Nat.ble j 9 then row0 else row0)))) else (bif Nat.ble j 16 then (bif Nat.ble j 13 then (bif Nat.ble j 11 then row0 else (bif Nat.ble j 12 then row0 else row0)) else (bif Nat.ble j 14 then row0 else (bif Nat.ble j 15 then row0 else row0))) else (bif Nat.ble j 19 then (bif Nat.ble j 17 then row0 else (bif Nat.ble j 18 then row0 else row0)) else (bif Nat.ble j 20 then row0 else (bif Nat.ble j 21 then row491 else row492))))) else (bif Nat.ble j 34 then (bif Nat.ble j 28 then (bif Nat.ble j 25 then (bif Nat.ble j 23 then row493 else (bif Nat.ble j 24 then row494 else row495)) else (bif Nat.ble j 26 then row496 else (bif Nat.ble j 27 then row497 else row498))) else (bif Nat.ble j 31 then (bif Nat.ble j 29 then row499 else (bif Nat.ble j 30 then row500 else row501)) else (bif Nat.ble j 32 then row502 else (bif Nat.ble j 33 then row503 else row504)))) else (bif Nat.ble j 40 then (bif Nat.ble j 37 then (bif Nat.ble j 35 then row505 else (bif Nat.ble j 36 then row506 else row507)) else (bif Nat.ble j 38 then row508 else (bif Nat.ble j 39 then row509 else row510))) else (bif Nat.ble j 43 then (bif Nat.ble j 41 then row511 else (bif Nat.ble j 42 then row512 else row513)) else (bif Nat.ble j 44 then row514 else (bif Nat.ble j 45 then row515 else row516)))))) else (bif Nat.ble j 70 then (bif Nat.ble j 58 then (bif Nat.ble j 52 then (bif Nat.ble j 49 then (bif Nat.ble j 47 then row517 else (bif Nat.ble j 48 then row518 else row519)) else (bif Nat.ble j 50 then row520 else (bif Nat.ble j 51 then row521 else row522))) else (bif Nat.ble j 55 then (bif Nat.ble j 53 then row523 else (bif Nat.ble j 54 then row524 else row525)) else (bif Nat.ble j 56 then row526 else (bif Nat.ble j 57 then row527 else row528)))) else (bif Nat.ble j 64 then (bif Nat.ble j 61 then (bif Nat.ble j 59 then row529 else (bif Nat.ble j 60 then row530 else row531)) else (bif Nat.ble j 62 then row532 else (bif Nat.ble j 63 then row533 else row534))) else (bif Nat.ble j 67 then (bif Nat.ble j 65 then row535 else (bif Nat.ble j 66 then row536 else row537)) else (bif Nat.ble j 68 then row538 else (bif Nat.ble j 69 then row539 else row540))))) else (bif Nat.ble j 82 then (bif Nat.ble j 76 then (bif Nat.ble j 73 then (bif Nat.ble j 71 then row541 else (bif Nat.ble j 72 then row542 else row543)) else (bif Nat.ble j 74 then row544 else (bif Nat.ble j 75 then row545 else row546))) else (bif Nat.ble j 79 then (bif Nat.ble j 77 then row547 else (bif Nat.ble j 78 then row548 else row549)) else (bif Nat.ble j 80 then row550 else (bif Nat.ble j 81 then row551 else row552)))) else (bif Nat.ble j 88 then (bif Nat.ble j 85 then (bif Nat.ble j 83 then row553 else (bif Nat.ble j 84 then row554 else row555)) else (bif Nat.ble j 86 then row556 else (bif Nat.ble j 87 then row0 else row0))) else (bif Nat.ble j 91 then (bif Nat.ble j 89 then row0 else (bif Nat.ble j 90 then row0 else row0)) else (bif Nat.ble j 92 then row0 else (bif Nat.ble j 93 then row0 else row0)))))))

def row557 : List (Nat × Nat) := [(21,681),(36,873),(52,726),(67,751),(83,675),(99,773),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,696),(321,488),(342,39)]

def row558 : List (Nat × Nat) := [(21,681),(36,873),(52,726),(67,751),(83,675),(99,773),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,696),(321,488),(337,39)]

def row559 : List (Nat × Nat) := [(21,681),(36,873),(52,726),(67,751),(83,675),(99,773),(115,762),(130,683),(146,713),(162,912),(178,913),(194,731),(226,782),(257,791),(289,696),(321,488),(332,39)]

def row560 : List (Nat × Nat) := [(25,664),(40,826),(55,835),(70,647),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(289,696),(321,488),(327,39)]

def row561 : List (Nat × Nat) := [(25,664),(40,826),(55,835),(70,647),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(289,696),(321,488),(322,39)]

def row562 : List (Nat × Nat) := [(25,664),(40,826),(55,835),(70,647),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(304,447),(317,56)]

def row563 : List (Nat × Nat) := [(25,864),(40,826),(55,724),(70,806),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(304,447),(312,56)]

def row564 : List (Nat × Nat) := [(25,864),(40,826),(55,724),(70,806),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(304,447),(307,56)]

def row565 : List (Nat × Nat) := [(25,864),(40,826),(55,724),(70,806),(85,245),(100,727),(115,918),(130,208),(146,324),(162,718),(178,175),(194,905),(210,764),(226,744),(242,116),(257,176),(273,594),(288,41),(302,447)]

def row566 : List (Nat × Nat) := [(26,654),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(288,53),(297,465)]

def row567 : List (Nat × Nat) := [(26,654),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(288,53),(292,465)]

def row568 : List (Nat × Nat) := [(26,654),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(287,53)]

def row569 : List (Nat × Nat) := [(26,769),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(273,321),(282,230)]

def row570 : List (Nat × Nat) := [(26,769),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(273,321),(277,230)]

def row571 : List (Nat × Nat) := [(26,769),(40,733),(55,845),(70,715),(85,558),(100,473),(115,623),(130,463),(146,480),(162,374),(178,588),(194,634),(210,505),(226,372),(242,545),(257,521),(272,321)]

def row572 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,187),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(257,143),(267,321)]

def row573 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,187),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(257,143),(262,321)]

def row574 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,187),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(257,143)]

def row575 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,783),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(252,143)]

def row576 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,783),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494),(247,143)]

def row577 : List (Nat × Nat) := [(29,517),(43,737),(70,469),(85,783),(100,271),(115,226),(130,122),(146,401),(162,322),(178,251),(194,346),(210,497),(226,301),(242,494)]

def row578 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161),(237,513)]

def row579 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161),(232,513)]

def row580 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(226,161),(227,513)]

def row581 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(222,161)]

def row582 : List (Nat × Nat) := [(43,349),(70,4),(85,402),(100,8),(115,188),(130,347),(146,500),(162,302),(178,516),(194,413),(210,3),(217,161)]

def row583 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361),(212,531)]

def row584 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361),(207,531)]

def row585 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361),(202,531)]

def row586 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,218),(167,77),(182,600),(197,361)]

def row587 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,240),(167,395),(182,621),(192,137)]

def row588 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(152,240),(167,395),(182,621),(187,137)]

def row589 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(152,240),(167,395),(182,621)]

def row590 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(152,241),(167,471),(177,160)]

def row591 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(152,241),(167,471),(172,160)]

def row592 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(152,241),(167,471)]

def row593 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(152,241),(162,471)]

def row594 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(152,379),(157,532)]

def row595 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(152,379)]

def row596 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(147,379)]

def row597 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(142,358)]

def row598 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100),(137,618)]

def row599 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100),(132,618)]

def row600 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100),(127,618)]

def row601 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(120,595),(122,243)]

def row602 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(117,595)]

def row603 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(112,595)]

def row604 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(107,337)]

def row605 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(102,337)]

def row606 : List (Nat × Nat) := [(59,201),(85,455),(97,557)]

def row607 : List (Nat × Nat) := [(59,201),(85,455),(92,557)]

def row608 : List (Nat × Nat) := [(59,201),(85,455),(87,557)]

def row609 : List (Nat × Nat) := [(59,201),(82,455)]

def row610 : List (Nat × Nat) := [(59,201),(77,455)]

def row611 : List (Nat × Nat) := [(59,201),(72,455)]

def row612 : List (Nat × Nat) := [(60,259),(67,125)]

def row613 : List (Nat × Nat) := [(60,259),(62,125)]

def row614 : List (Nat × Nat) := [(57,259)]

def row615 : List (Nat × Nat) := [(52,259)]

def row616 : List (Nat × Nat) := [(47,259)]

def row617 : List (Nat × Nat) := [(42,259)]

def rowsT8 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 45 then (bif Nat.ble j 22 then (bif Nat.ble j 10 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 7 then (bif Nat.ble j 5 then row0 else (bif Nat.ble j 6 then row0 else row0)) else (bif Nat.ble j 8 then row0 else (bif Nat.ble j 9 then row0 else row0)))) else (bif Nat.ble j 16 then (bif Nat.ble j 13 then (bif Nat.ble j 11 then row0 else (bif Nat.ble j 12 then row0 else row0)) else (bif Nat.ble j 14 then row0 else (bif Nat.ble j 15 then row0 else row0))) else (bif Nat.ble j 19 then (bif Nat.ble j 17 then row0 else (bif Nat.ble j 18 then row0 else row0)) else (bif Nat.ble j 20 then row0 else (bif Nat.ble j 21 then row0 else row0))))) else (bif Nat.ble j 33 then (bif Nat.ble j 27 then (bif Nat.ble j 24 then (bif Nat.ble j 23 then row0 else row557) else (bif Nat.ble j 25 then row558 else (bif Nat.ble j 26 then row559 else row560))) else (bif Nat.ble j 30 then (bif Nat.ble j 28 then row561 else (bif Nat.ble j 29 then row562 else row563)) else (bif Nat.ble j 31 then row564 else (bif Nat.ble j 32 then row565 else row566)))) else (bif Nat.ble j 39 then (bif Nat.ble j 36 then (bif Nat.ble j 34 then row567 else (bif Nat.ble j 35 then row568 else row569)) else (bif Nat.ble j 37 then row570 else (bif Nat.ble j 38 then row571 else row572))) else (bif Nat.ble j 42 then (bif Nat.ble j 40 then row573 else (bif Nat.ble j 41 then row574 else row575)) else (bif Nat.ble j 43 then row576 else (bif Nat.ble j 44 then row577 else row578)))))) else (bif Nat.ble j 68 then (bif Nat.ble j 56 then (bif Nat.ble j 50 then (bif Nat.ble j 47 then (bif Nat.ble j 46 then row579 else row580) else (bif Nat.ble j 48 then row581 else (bif Nat.ble j 49 then row582 else row583))) else (bif Nat.ble j 53 then (bif Nat.ble j 51 then row584 else (bif Nat.ble j 52 then row585 else row586)) else (bif Nat.ble j 54 then row587 else (bif Nat.ble j 55 then row588 else row589)))) else (bif Nat.ble j 62 then (bif Nat.ble j 59 then (bif Nat.ble j 57 then row590 else (bif Nat.ble j 58 then row591 else row592)) else (bif Nat.ble j 60 then row593 else (bif Nat.ble j 61 then row594 else row595))) else (bif Nat.ble j 65 then (bif Nat.ble j 63 then row596 else (bif Nat.ble j 64 then row597 else row598)) else (bif Nat.ble j 66 then row599 else (bif Nat.ble j 67 then row600 else row601))))) else (bif Nat.ble j 80 then (bif Nat.ble j 74 then (bif Nat.ble j 71 then (bif Nat.ble j 69 then row602 else (bif Nat.ble j 70 then row603 else row604)) else (bif Nat.ble j 72 then row605 else (bif Nat.ble j 73 then row606 else row607))) else (bif Nat.ble j 77 then (bif Nat.ble j 75 then row608 else (bif Nat.ble j 76 then row609 else row610)) else (bif Nat.ble j 78 then row611 else (bif Nat.ble j 79 then row612 else row613)))) else (bif Nat.ble j 86 then (bif Nat.ble j 83 then (bif Nat.ble j 81 then row614 else (bif Nat.ble j 82 then row615 else row616)) else (bif Nat.ble j 84 then row617 else (bif Nat.ble j 85 then row0 else row0))) else (bif Nat.ble j 89 then (bif Nat.ble j 87 then row0 else (bif Nat.ble j 88 then row0 else row0)) else (bif Nat.ble j 90 then row0 else (bif Nat.ble j 91 then row0 else row0)))))))

def row618 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(289,696),(318,488)]

def row619 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(289,696),(313,488)]

def row620 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(273,594),(288,41),(304,447),(308,56)]

def row621 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(273,594),(288,41),(303,447)]

def row622 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(273,594),(288,41),(298,447)]

def row623 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(273,594),(288,41),(293,447)]

def row624 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(288,53)]

def row625 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(283,53)]

def row626 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(278,53)]

def row627 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(273,406)]

def row628 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(268,406)]

def row629 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(263,406)]

def row630 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(242,306),(257,405),(258,406)]

def row631 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(242,306),(253,405)]

def row632 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(242,306),(248,405)]

def row633 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(242,306),(243,405)]

def row634 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(238,13)]

def row635 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(233,13)]

def row636 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(210,434),(226,477),(228,13)]

def row637 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(210,434),(223,477)]

def row638 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(210,434),(218,477)]

def row639 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(210,434),(213,477)]

def row640 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(208,434)]

def row641 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(154,181),(170,81),(187,362),(203,414)]

def row642 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(154,181),(170,81),(187,362),(198,414)]

def row643 : List (Nat × Nat) := [(35,225),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(154,181),(170,81),(187,362),(193,414)]

def row644 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(154,181),(170,81),(187,362),(188,414)]

def row645 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(154,514),(170,202),(183,102)]

def row646 : List (Nat × Nat) := [(35,273),(49,566),(64,269),(78,587),(93,459),(108,519),(123,28),(137,80),(154,514),(170,202),(178,102)]

def row647 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(154,514),(170,202),(173,102)]

def row648 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(153,392),(168,493)]

def row649 : List (Nat × Nat) := [(49,630),(64,425),(78,482),(93,478),(108,282),(123,335),(137,577),(153,392),(163,493)]

def row650 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(153,392),(158,493)]

def row651 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(153,392)]

def row652 : List (Nat × Nat) := [(49,272),(64,425),(78,482),(93,478),(108,282),(123,335),(137,336),(148,141)]

def row653 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(143,141)]

def row654 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(137,451),(138,141)]

def row655 : List (Nat × Nat) := [(52,87),(78,502),(93,204),(108,216),(123,360),(133,451)]

def row656 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100),(128,618)]

def row657 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(123,100)]

def row658 : List (Nat × Nat) := [(52,170),(78,479),(93,204),(108,216),(118,100)]

def row659 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337),(113,595)]

def row660 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(108,337)]

def row661 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(103,337)]

def row662 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222),(98,337)]

def row663 : List (Nat × Nat) := [(52,63),(65,305),(78,498),(93,222)]

def row664 : List (Nat × Nat) := [(58,117),(73,382),(88,228)]

def row665 : List (Nat × Nat) := [(58,117),(73,382),(83,228)]

def row666 : List (Nat × Nat) := [(58,117),(73,382),(78,228)]

def row667 : List (Nat × Nat) := [(58,117),(73,382)]

def row668 : List (Nat × Nat) := [(58,117),(68,382)]

def row669 : List (Nat × Nat) := [(58,117),(63,382)]

def row670 : List (Nat × Nat) := [(46,448),(58,206)]

def row671 : List (Nat × Nat) := [(46,448),(53,206)]

def row672 : List (Nat × Nat) := [(46,448),(48,206)]

def row673 : List (Nat × Nat) := [(43,448)]

def row674 : List (Nat × Nat) := [(38,448)]

def rowsT9 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 44 then (bif Nat.ble j 21 then (bif Nat.ble j 10 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 7 then (bif Nat.ble j 5 then row0 else (bif Nat.ble j 6 then row0 else row0)) else (bif Nat.ble j 8 then row0 else (bif Nat.ble j 9 then row0 else row0)))) else (bif Nat.ble j 15 then (bif Nat.ble j 12 then (bif Nat.ble j 11 then row0 else row0) else (bif Nat.ble j 13 then row0 else (bif Nat.ble j 14 then row0 else row0))) else (bif Nat.ble j 18 then (bif Nat.ble j 16 then row0 else (bif Nat.ble j 17 then row0 else row0)) else (bif Nat.ble j 19 then row0 else (bif Nat.ble j 20 then row0 else row0))))) else (bif Nat.ble j 32 then (bif Nat.ble j 26 then (bif Nat.ble j 23 then (bif Nat.ble j 22 then row0 else row0) else (bif Nat.ble j 24 then row0 else (bif Nat.ble j 25 then row0 else row0))) else (bif Nat.ble j 29 then (bif Nat.ble j 27 then row618 else (bif Nat.ble j 28 then row619 else row620)) else (bif Nat.ble j 30 then row621 else (bif Nat.ble j 31 then row622 else row623)))) else (bif Nat.ble j 38 then (bif Nat.ble j 35 then (bif Nat.ble j 33 then row624 else (bif Nat.ble j 34 then row625 else row626)) else (bif Nat.ble j 36 then row627 else (bif Nat.ble j 37 then row628 else row629))) else (bif Nat.ble j 41 then (bif Nat.ble j 39 then row630 else (bif Nat.ble j 40 then row631 else row632)) else (bif Nat.ble j 42 then row633 else (bif Nat.ble j 43 then row634 else row635)))))) else (bif Nat.ble j 67 then (bif Nat.ble j 55 then (bif Nat.ble j 49 then (bif Nat.ble j 46 then (bif Nat.ble j 45 then row636 else row637) else (bif Nat.ble j 47 then row638 else (bif Nat.ble j 48 then row639 else row640))) else (bif Nat.ble j 52 then (bif Nat.ble j 50 then row641 else (bif Nat.ble j 51 then row642 else row643)) else (bif Nat.ble j 53 then row644 else (bif Nat.ble j 54 then row645 else row646)))) else (bif Nat.ble j 61 then (bif Nat.ble j 58 then (bif Nat.ble j 56 then row647 else (bif Nat.ble j 57 then row648 else row649)) else (bif Nat.ble j 59 then row650 else (bif Nat.ble j 60 then row651 else row652))) else (bif Nat.ble j 64 then (bif Nat.ble j 62 then row653 else (bif Nat.ble j 63 then row654 else row655)) else (bif Nat.ble j 65 then row656 else (bif Nat.ble j 66 then row657 else row658))))) else (bif Nat.ble j 78 then (bif Nat.ble j 72 then (bif Nat.ble j 69 then (bif Nat.ble j 68 then row659 else row660) else (bif Nat.ble j 70 then row661 else (bif Nat.ble j 71 then row662 else row663))) else (bif Nat.ble j 75 then (bif Nat.ble j 73 then row664 else (bif Nat.ble j 74 then row665 else row666)) else (bif Nat.ble j 76 then row667 else (bif Nat.ble j 77 then row668 else row669)))) else (bif Nat.ble j 84 then (bif Nat.ble j 81 then (bif Nat.ble j 79 then row670 else (bif Nat.ble j 80 then row671 else row672)) else (bif Nat.ble j 82 then row673 else (bif Nat.ble j 83 then row674 else row0))) else (bif Nat.ble j 87 then (bif Nat.ble j 85 then row0 else (bif Nat.ble j 86 then row0 else row0)) else (bif Nat.ble j 88 then row0 else (bif Nat.ble j 89 then row0 else row0)))))))

def row675 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(273,486),(288,427),(294,447)]

def row676 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(273,486),(288,427),(289,447)]

def row677 : List (Nat × Nat) := [(24,795),(39,758),(54,888),(69,672),(85,822),(100,832),(115,70),(130,631),(146,899),(162,591),(178,883),(194,859),(210,901),(226,885),(242,21),(257,235),(273,486),(284,427)]

def row678 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(273,486),(279,427)]

def row679 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(273,486),(274,427)]

def row680 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(269,486)]

def row681 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(264,406)]

def row682 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(257,210),(259,406)]

def row683 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,127),(100,604),(115,151),(130,15),(146,94),(162,635),(178,37),(194,568),(210,312),(226,567),(242,565),(254,210)]

def row684 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(242,306),(249,405)]

def row685 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(242,306),(244,405)]

def row686 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(239,306)]

def row687 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(234,306)]

def row688 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(226,458),(229,13)]

def row689 : List (Nat × Nat) := [(41,766),(55,746),(69,48),(85,93),(100,190),(115,484),(130,252),(146,191),(162,129),(178,287),(194,400),(210,437),(224,458)]

def row690 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(210,434),(219,477)]

def row691 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(210,434),(214,477)]

def row692 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(209,434)]

def row693 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(204,434)]

def row694 : List (Nat × Nat) := [(41,369),(69,231),(85,211),(100,209),(115,171),(130,564),(146,609),(162,124),(178,183),(194,417),(199,434)]

def row695 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81),(187,362),(194,414)]

def row696 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81),(187,362),(189,414)]

def row697 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81),(184,362)]

def row698 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81),(179,362)]

def row699 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,514),(170,202),(174,102)]

def row700 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,514),(169,202)]

def row701 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(154,514),(164,202)]

def row702 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(153,392),(159,493)]

def row703 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(153,392),(154,493)]

def row704 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(149,392)]

def row705 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(144,392)]

def row706 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(139,141)]

def row707 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(134,554)]

def row708 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(129,554)]

def row709 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(124,554)]

def row710 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(119,284)]

def row711 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(114,284)]

def row712 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(109,284)]

def row713 : List (Nat × Nat) := [(52,7),(78,286),(104,43)]

def row714 : List (Nat × Nat) := [(52,7),(78,286),(99,43)]

def row715 : List (Nat × Nat) := [(52,7),(78,286),(94,43)]

def row716 : List (Nat × Nat) := [(52,7),(78,286),(89,43)]

def row717 : List (Nat × Nat) := [(52,7),(78,286),(84,43)]

def row718 : List (Nat × Nat) := [(58,117),(73,382),(79,228)]

def row719 : List (Nat × Nat) := [(58,117),(73,382),(74,228)]

def row720 : List (Nat × Nat) := [(58,117),(69,382)]

def row721 : List (Nat × Nat) := [(58,117),(64,382)]

def row722 : List (Nat × Nat) := [(58,117),(59,382)]

def row723 : List (Nat × Nat) := [(54,117)]

def row724 : List (Nat × Nat) := [(46,448),(49,206)]

def row725 : List (Nat × Nat) := [(44,448)]

def row726 : List (Nat × Nat) := [(39,448)]

def rowsT10 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 43 then (bif Nat.ble j 21 then (bif Nat.ble j 10 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 7 then (bif Nat.ble j 5 then row0 else (bif Nat.ble j 6 then row0 else row0)) else (bif Nat.ble j 8 then row0 else (bif Nat.ble j 9 then row0 else row0)))) else (bif Nat.ble j 15 then (bif Nat.ble j 12 then (bif Nat.ble j 11 then row0 else row0) else (bif Nat.ble j 13 then row0 else (bif Nat.ble j 14 then row0 else row0))) else (bif Nat.ble j 18 then (bif Nat.ble j 16 then row0 else (bif Nat.ble j 17 then row0 else row0)) else (bif Nat.ble j 19 then row0 else (bif Nat.ble j 20 then row0 else row0))))) else (bif Nat.ble j 32 then (bif Nat.ble j 26 then (bif Nat.ble j 23 then (bif Nat.ble j 22 then row0 else row0) else (bif Nat.ble j 24 then row0 else (bif Nat.ble j 25 then row0 else row0))) else (bif Nat.ble j 29 then (bif Nat.ble j 27 then row0 else (bif Nat.ble j 28 then row0 else row0)) else (bif Nat.ble j 30 then row675 else (bif Nat.ble j 31 then row676 else row677)))) else (bif Nat.ble j 37 then (bif Nat.ble j 34 then (bif Nat.ble j 33 then row678 else row679) else (bif Nat.ble j 35 then row680 else (bif Nat.ble j 36 then row681 else row682))) else (bif Nat.ble j 40 then (bif Nat.ble j 38 then row683 else (bif Nat.ble j 39 then row684 else row685)) else (bif Nat.ble j 41 then row686 else (bif Nat.ble j 42 then row687 else row688)))))) else (bif Nat.ble j 65 then (bif Nat.ble j 54 then (bif Nat.ble j 48 then (bif Nat.ble j 45 then (bif Nat.ble j 44 then row689 else row690) else (bif Nat.ble j 46 then row691 else (bif Nat.ble j 47 then row692 else row693))) else (bif Nat.ble j 51 then (bif Nat.ble j 49 then row694 else (bif Nat.ble j 50 then row695 else row696)) else (bif Nat.ble j 52 then row697 else (bif Nat.ble j 53 then row698 else row699)))) else (bif Nat.ble j 59 then (bif Nat.ble j 56 then (bif Nat.ble j 55 then row700 else row701) else (bif Nat.ble j 57 then row702 else (bif Nat.ble j 58 then row703 else row704))) else (bif Nat.ble j 62 then (bif Nat.ble j 60 then row705 else (bif Nat.ble j 61 then row706 else row707)) else (bif Nat.ble j 63 then row708 else (bif Nat.ble j 64 then row709 else row710))))) else (bif Nat.ble j 76 then (bif Nat.ble j 70 then (bif Nat.ble j 67 then (bif Nat.ble j 66 then row711 else row712) else (bif Nat.ble j 68 then row713 else (bif Nat.ble j 69 then row714 else row715))) else (bif Nat.ble j 73 then (bif Nat.ble j 71 then row716 else (bif Nat.ble j 72 then row717 else row718)) else (bif Nat.ble j 74 then row719 else (bif Nat.ble j 75 then row720 else row721)))) else (bif Nat.ble j 82 then (bif Nat.ble j 79 then (bif Nat.ble j 77 then row722 else (bif Nat.ble j 78 then row723 else row724)) else (bif Nat.ble j 80 then row725 else (bif Nat.ble j 81 then row726 else row0))) else (bif Nat.ble j 85 then (bif Nat.ble j 83 then row0 else (bif Nat.ble j 84 then row0 else row0)) else (bif Nat.ble j 86 then row0 else (bif Nat.ble j 87 then row0 else row0)))))))

def row727 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(242,254),(257,327),(270,486)]

def row728 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(242,254),(257,327),(265,486)]

def row729 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(242,254),(257,327),(260,486)]

def row730 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(242,254),(255,327)]

def row731 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(242,254),(250,327)]

def row732 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(242,254),(245,327)]

def row733 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,437),(226,458),(240,306)]

def row734 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,437),(226,458),(235,306)]

def row735 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,437),(226,458),(230,306)]

def row736 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,437),(225,458)]

def row737 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,437),(220,458)]

def row738 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,437),(215,458)]

def row739 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(194,186),(210,385)]

def row740 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(194,186),(205,385)]

def row741 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(194,186),(200,385)]

def row742 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(194,186),(195,385)]

def row743 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(190,186)]

def row744 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81),(185,362)]

def row745 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81),(180,362)]

def row746 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81),(175,362)]

def row747 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,181),(170,81)]

def row748 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,514),(165,202)]

def row749 : List (Nat × Nat) := [(34,14),(49,739),(64,95),(78,426),(93,232),(108,68),(123,582),(137,538),(154,514),(160,202)]

def row750 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(154,514),(155,202)]

def row751 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(150,392)]

def row752 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(145,392)]

def row753 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(137,24),(140,392)]

def row754 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(135,24)]

def row755 : List (Nat × Nat) := [(49,562),(64,256),(78,192),(93,108),(108,495),(123,394),(130,24)]

def row756 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(125,554)]

def row757 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(120,554)]

def row758 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(115,554)]

def row759 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(108,203),(110,284)]

def row760 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(105,203)]

def row761 : List (Nat × Nat) := [(52,543),(78,460),(93,246),(100,203)]

def row762 : List (Nat × Nat) := [(52,7),(78,286),(95,43)]

def row763 : List (Nat × Nat) := [(52,7),(78,286),(90,43)]

def row764 : List (Nat × Nat) := [(52,7),(78,286),(85,43)]

def row765 : List (Nat × Nat) := [(52,7),(78,286),(80,43)]

def row766 : List (Nat × Nat) := [(52,7),(75,286)]

def row767 : List (Nat × Nat) := [(44,281),(58,381),(70,291)]

def row768 : List (Nat × Nat) := [(44,281),(58,381),(65,291)]

def row769 : List (Nat × Nat) := [(44,281),(58,381),(60,291)]

def row770 : List (Nat × Nat) := [(44,281),(55,381)]

def row771 : List (Nat × Nat) := [(44,281),(50,381)]

def row772 : List (Nat × Nat) := [(44,281),(45,381)]

def row773 : List (Nat × Nat) := [(40,448)]

def row774 : List (Nat × Nat) := [(35,448)]

def rowsT11 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 43 then (bif Nat.ble j 21 then (bif Nat.ble j 10 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 7 then (bif Nat.ble j 5 then row0 else (bif Nat.ble j 6 then row0 else row0)) else (bif Nat.ble j 8 then row0 else (bif Nat.ble j 9 then row0 else row0)))) else (bif Nat.ble j 15 then (bif Nat.ble j 12 then (bif Nat.ble j 11 then row0 else row0) else (bif Nat.ble j 13 then row0 else (bif Nat.ble j 14 then row0 else row0))) else (bif Nat.ble j 18 then (bif Nat.ble j 16 then row0 else (bif Nat.ble j 17 then row0 else row0)) else (bif Nat.ble j 19 then row0 else (bif Nat.ble j 20 then row0 else row0))))) else (bif Nat.ble j 32 then (bif Nat.ble j 26 then (bif Nat.ble j 23 then (bif Nat.ble j 22 then row0 else row0) else (bif Nat.ble j 24 then row0 else (bif Nat.ble j 25 then row0 else row0))) else (bif Nat.ble j 29 then (bif Nat.ble j 27 then row0 else (bif Nat.ble j 28 then row0 else row0)) else (bif Nat.ble j 30 then row0 else (bif Nat.ble j 31 then row0 else row0)))) else (bif Nat.ble j 37 then (bif Nat.ble j 34 then (bif Nat.ble j 33 then row727 else row728) else (bif Nat.ble j 35 then row729 else (bif Nat.ble j 36 then row730 else row731))) else (bif Nat.ble j 40 then (bif Nat.ble j 38 then row732 else (bif Nat.ble j 39 then row733 else row734)) else (bif Nat.ble j 41 then row735 else (bif Nat.ble j 42 then row736 else row737)))))) else (bif Nat.ble j 65 then (bif Nat.ble j 54 then (bif Nat.ble j 48 then (bif Nat.ble j 45 then (bif Nat.ble j 44 then row738 else row739) else (bif Nat.ble j 46 then row740 else (bif Nat.ble j 47 then row741 else row742))) else (bif Nat.ble j 51 then (bif Nat.ble j 49 then row743 else (bif Nat.ble j 50 then row744 else row745)) else (bif Nat.ble j 52 then row746 else (bif Nat.ble j 53 then row747 else row748)))) else (bif Nat.ble j 59 then (bif Nat.ble j 56 then (bif Nat.ble j 55 then row749 else row750) else (bif Nat.ble j 57 then row751 else (bif Nat.ble j 58 then row752 else row753))) else (bif Nat.ble j 62 then (bif Nat.ble j 60 then row754 else (bif Nat.ble j 61 then row755 else row756)) else (bif Nat.ble j 63 then row757 else (bif Nat.ble j 64 then row758 else row759))))) else (bif Nat.ble j 76 then (bif Nat.ble j 70 then (bif Nat.ble j 67 then (bif Nat.ble j 66 then row760 else row761) else (bif Nat.ble j 68 then row762 else (bif Nat.ble j 69 then row763 else row764))) else (bif Nat.ble j 73 then (bif Nat.ble j 71 then row765 else (bif Nat.ble j 72 then row766 else row767)) else (bif Nat.ble j 74 then row768 else (bif Nat.ble j 75 then row769 else row770)))) else (bif Nat.ble j 81 then (bif Nat.ble j 78 then (bif Nat.ble j 77 then row771 else row772) else (bif Nat.ble j 79 then row773 else (bif Nat.ble j 80 then row774 else row0))) else (bif Nat.ble j 84 then (bif Nat.ble j 82 then row0 else (bif Nat.ble j 83 then row0 else row0)) else (bif Nat.ble j 85 then row0 else (bif Nat.ble j 86 then row0 else row0)))))))

def row775 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(242,254),(246,327)]

def row776 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(241,254)]

def row777 : List (Nat × Nat) := [(39,679),(54,871),(69,778),(85,128),(100,841),(115,132),(130,114),(146,294),(162,487),(178,549),(194,133),(210,72),(226,547),(236,254)]

def row778 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,585),(226,71),(231,306)]

def row779 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,585),(226,71)]

def row780 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,585),(221,71)]

def row781 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,585),(216,71)]

def row782 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(210,585),(211,71)]

def row783 : List (Nat × Nat) := [(41,766),(55,686),(69,877),(85,152),(100,375),(115,389),(130,590),(146,485),(162,504),(178,610),(194,288),(206,585)]

def row784 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(194,186),(201,385)]

def row785 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(194,186),(196,385)]

def row786 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(191,186)]

def row787 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(186,186)]

def row788 : List (Nat × Nat) := [(41,784),(69,150),(85,446),(100,54),(115,233),(130,525),(146,440),(162,499),(178,542),(181,186)]

def row789 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(154,181),(170,81),(176,362)]

def row790 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(154,181),(170,81),(171,362)]

def row791 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(154,181),(166,81)]

def row792 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(154,181),(161,81)]

def row793 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(154,514),(156,202)]

def row794 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,34),(107,10),(122,106),(137,247),(151,514)]

def row795 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106),(137,247),(146,514)]

def row796 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106),(137,247),(141,392)]

def row797 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106),(136,247)]

def row798 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106),(131,247)]

def row799 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(90,522),(102,49),(114,365),(126,11)]

def row800 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(90,522),(102,49),(114,365),(121,11)]

def row801 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(102,49),(114,365),(116,11)]

def row802 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(102,49),(111,365)]

def row803 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(102,49),(106,365)]

def row804 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(89,32),(101,424)]

def row805 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(89,32),(96,424)]

def row806 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(89,32),(91,424)]

def row807 : List (Nat × Nat) := [(38,185),(50,88),(77,481),(86,32)]

def row808 : List (Nat × Nat) := [(38,185),(50,88),(77,481),(81,32)]

def row809 : List (Nat × Nat) := [(38,185),(50,88),(76,481)]

def row810 : List (Nat × Nat) := [(38,185),(50,88),(71,481)]

def row811 : List (Nat × Nat) := [(38,185),(50,88),(66,481)]

def row812 : List (Nat × Nat) := [(44,281),(58,381),(61,291)]

def row813 : List (Nat × Nat) := [(44,281),(56,381)]

def row814 : List (Nat × Nat) := [(44,281),(51,381)]

def row815 : List (Nat × Nat) := [(44,281),(46,381)]

def row816 : List (Nat × Nat) := [(41,281)]

def row817 : List (Nat × Nat) := [(36,281)]

def rowsT12 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 42 then (bif Nat.ble j 20 then (bif Nat.ble j 9 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 6 then (bif Nat.ble j 5 then row0 else row0) else (bif Nat.ble j 7 then row0 else (bif Nat.ble j 8 then row0 else row0)))) else (bif Nat.ble j 14 then (bif Nat.ble j 11 then (bif Nat.ble j 10 then row0 else row0) else (bif Nat.ble j 12 then row0 else (bif Nat.ble j 13 then row0 else row0))) else (bif Nat.ble j 17 then (bif Nat.ble j 15 then row0 else (bif Nat.ble j 16 then row0 else row0)) else (bif Nat.ble j 18 then row0 else (bif Nat.ble j 19 then row0 else row0))))) else (bif Nat.ble j 31 then (bif Nat.ble j 25 then (bif Nat.ble j 22 then (bif Nat.ble j 21 then row0 else row0) else (bif Nat.ble j 23 then row0 else (bif Nat.ble j 24 then row0 else row0))) else (bif Nat.ble j 28 then (bif Nat.ble j 26 then row0 else (bif Nat.ble j 27 then row0 else row0)) else (bif Nat.ble j 29 then row0 else (bif Nat.ble j 30 then row0 else row0)))) else (bif Nat.ble j 36 then (bif Nat.ble j 33 then (bif Nat.ble j 32 then row0 else row0) else (bif Nat.ble j 34 then row0 else (bif Nat.ble j 35 then row0 else row775))) else (bif Nat.ble j 39 then (bif Nat.ble j 37 then row776 else (bif Nat.ble j 38 then row777 else row778)) else (bif Nat.ble j 40 then row779 else (bif Nat.ble j 41 then row780 else row781)))))) else (bif Nat.ble j 63 then (bif Nat.ble j 52 then (bif Nat.ble j 47 then (bif Nat.ble j 44 then (bif Nat.ble j 43 then row782 else row783) else (bif Nat.ble j 45 then row784 else (bif Nat.ble j 46 then row785 else row786))) else (bif Nat.ble j 49 then (bif Nat.ble j 48 then row787 else row788) else (bif Nat.ble j 50 then row789 else (bif Nat.ble j 51 then row790 else row791)))) else (bif Nat.ble j 57 then (bif Nat.ble j 54 then (bif Nat.ble j 53 then row792 else row793) else (bif Nat.ble j 55 then row794 else (bif Nat.ble j 56 then row795 else row796))) else (bif Nat.ble j 60 then (bif Nat.ble j 58 then row797 else (bif Nat.ble j 59 then row798 else row799)) else (bif Nat.ble j 61 then row800 else (bif Nat.ble j 62 then row801 else row802))))) else (bif Nat.ble j 74 then (bif Nat.ble j 68 then (bif Nat.ble j 65 then (bif Nat.ble j 64 then row803 else row804) else (bif Nat.ble j 66 then row805 else (bif Nat.ble j 67 then row806 else row807))) else (bif Nat.ble j 71 then (bif Nat.ble j 69 then row808 else (bif Nat.ble j 70 then row809 else row810)) else (bif Nat.ble j 72 then row811 else (bif Nat.ble j 73 then row812 else row813)))) else (bif Nat.ble j 79 then (bif Nat.ble j 76 then (bif Nat.ble j 75 then row814 else row815) else (bif Nat.ble j 77 then row816 else (bif Nat.ble j 78 then row817 else row0))) else (bif Nat.ble j 82 then (bif Nat.ble j 80 then row0 else (bif Nat.ble j 81 then row0 else row0)) else (bif Nat.ble j 83 then row0 else (bif Nat.ble j 84 then row0 else row0)))))))

def row818 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(194,33),(210,585),(222,71)]

def row819 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(194,33),(210,585),(217,71)]

def row820 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(194,33),(210,585),(212,71)]

def row821 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(194,33),(207,585)]

def row822 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(194,33),(202,585)]

def row823 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(194,33),(197,585)]

def row824 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(177,403),(192,445)]

def row825 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(177,403),(187,445)]

def row826 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(177,403),(182,445)]

def row827 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(177,403)]

def row828 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(172,403)]

def row829 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(152,146),(167,308)]

def row830 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(152,146),(162,308)]

def row831 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(152,146),(157,308)]

def row832 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(152,146)]

def row833 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,589),(107,443),(122,50),(137,438),(147,146)]

def row834 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,34),(107,10),(122,106),(137,247),(142,146)]

def row835 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106),(137,247)]

def row836 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106),(132,247)]

def row837 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106),(127,247)]

def row838 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,34),(107,10),(122,106)]

def row839 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(90,522),(102,49),(114,365),(117,11)]

def row840 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(90,522),(102,49),(112,365)]

def row841 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(102,49),(107,365)]

def row842 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(102,49)]

def row843 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(97,49)]

def row844 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(89,32),(92,424)]

def row845 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(87,32)]

def row846 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(82,32)]

def row847 : List (Nat × Nat) := [(38,185),(50,88),(77,481)]

def row848 : List (Nat × Nat) := [(38,185),(50,88),(72,481)]

def row849 : List (Nat × Nat) := [(38,185),(50,88),(67,481)]

def row850 : List (Nat × Nat) := [(38,185),(50,88),(62,481)]

def row851 : List (Nat × Nat) := [(38,185),(50,88),(57,481)]

def row852 : List (Nat × Nat) := [(40,82),(52,91)]

def row853 : List (Nat × Nat) := [(40,82),(47,91)]

def row854 : List (Nat × Nat) := [(40,82),(42,91)]

def row855 : List (Nat × Nat) := [(37,82)]

def row856 : List (Nat × Nat) := [(32,82)]

def rowsT13 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 41 then (bif Nat.ble j 20 then (bif Nat.ble j 9 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 6 then (bif Nat.ble j 5 then row0 else row0) else (bif Nat.ble j 7 then row0 else (bif Nat.ble j 8 then row0 else row0)))) else (bif Nat.ble j 14 then (bif Nat.ble j 11 then (bif Nat.ble j 10 then row0 else row0) else (bif Nat.ble j 12 then row0 else (bif Nat.ble j 13 then row0 else row0))) else (bif Nat.ble j 17 then (bif Nat.ble j 15 then row0 else (bif Nat.ble j 16 then row0 else row0)) else (bif Nat.ble j 18 then row0 else (bif Nat.ble j 19 then row0 else row0))))) else (bif Nat.ble j 30 then (bif Nat.ble j 25 then (bif Nat.ble j 22 then (bif Nat.ble j 21 then row0 else row0) else (bif Nat.ble j 23 then row0 else (bif Nat.ble j 24 then row0 else row0))) else (bif Nat.ble j 27 then (bif Nat.ble j 26 then row0 else row0) else (bif Nat.ble j 28 then row0 else (bif Nat.ble j 29 then row0 else row0)))) else (bif Nat.ble j 35 then (bif Nat.ble j 32 then (bif Nat.ble j 31 then row0 else row0) else (bif Nat.ble j 33 then row0 else (bif Nat.ble j 34 then row0 else row0))) else (bif Nat.ble j 38 then (bif Nat.ble j 36 then row0 else (bif Nat.ble j 37 then row0 else row0)) else (bif Nat.ble j 39 then row818 else (bif Nat.ble j 40 then row819 else row820)))))) else (bif Nat.ble j 62 then (bif Nat.ble j 51 then (bif Nat.ble j 46 then (bif Nat.ble j 43 then (bif Nat.ble j 42 then row821 else row822) else (bif Nat.ble j 44 then row823 else (bif Nat.ble j 45 then row824 else row825))) else (bif Nat.ble j 48 then (bif Nat.ble j 47 then row826 else row827) else (bif Nat.ble j 49 then row828 else (bif Nat.ble j 50 then row829 else row830)))) else (bif Nat.ble j 56 then (bif Nat.ble j 53 then (bif Nat.ble j 52 then row831 else row832) else (bif Nat.ble j 54 then row833 else (bif Nat.ble j 55 then row834 else row835))) else (bif Nat.ble j 59 then (bif Nat.ble j 57 then row836 else (bif Nat.ble j 58 then row837 else row838)) else (bif Nat.ble j 60 then row839 else (bif Nat.ble j 61 then row840 else row841))))) else (bif Nat.ble j 72 then (bif Nat.ble j 67 then (bif Nat.ble j 64 then (bif Nat.ble j 63 then row842 else row843) else (bif Nat.ble j 65 then row844 else (bif Nat.ble j 66 then row845 else row846))) else (bif Nat.ble j 69 then (bif Nat.ble j 68 then row847 else row848) else (bif Nat.ble j 70 then row849 else (bif Nat.ble j 71 then row850 else row851)))) else (bif Nat.ble j 77 then (bif Nat.ble j 74 then (bif Nat.ble j 73 then row852 else row853) else (bif Nat.ble j 75 then row854 else (bif Nat.ble j 76 then row855 else row856))) else (bif Nat.ble j 80 then (bif Nat.ble j 78 then row0 else (bif Nat.ble j 79 then row0 else row0)) else (bif Nat.ble j 81 then row0 else (bif Nat.ble j 82 then row0 else row0)))))))

def row857 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(194,33),(198,585)]

def row858 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(193,33)]

def row859 : List (Nat × Nat) := [(41,861),(69,886),(85,848),(100,276),(115,213),(130,194),(146,526),(162,524),(178,169),(188,33)]

def row860 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(177,403),(183,445)]

def row861 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(177,403),(178,445)]

def row862 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(173,403)]

def row863 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(168,403)]

def row864 : List (Nat × Nat) := [(41,813),(69,712),(85,906),(100,391),(115,212),(130,293),(146,386),(162,442),(163,403)]

def row865 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,390),(107,36),(122,350),(137,149),(152,146),(158,308)]

def row866 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,390),(107,36),(122,350),(137,149),(152,146),(153,308)]

def row867 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,390),(107,36),(122,350),(137,149),(148,146)]

def row868 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,390),(107,36),(122,350),(137,149),(143,146)]

def row869 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,390),(107,36),(122,350),(137,149),(138,146)]

def row870 : List (Nat × Nat) := [(32,275),(47,644),(62,678),(77,313),(92,131),(107,253),(122,523),(133,633)]

def row871 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,131),(107,253),(122,523),(128,633)]

def row872 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,131),(107,253),(122,523),(123,633)]

def row873 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,131),(107,253),(118,523)]

def row874 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(92,131),(107,253),(113,523)]

def row875 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(90,522),(102,49),(108,365)]

def row876 : List (Nat × Nat) := [(34,388),(47,255),(62,354),(77,274),(90,522),(102,49),(103,365)]

def row877 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(98,49)]

def row878 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(90,522),(93,49)]

def row879 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(88,522)]

def row880 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(83,32)]

def row881 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(77,51),(78,32)]

def row882 : List (Nat × Nat) := [(37,608),(50,290),(64,35),(73,51)]

def row883 : List (Nat × Nat) := [(38,185),(50,88),(68,329)]

def row884 : List (Nat × Nat) := [(38,185),(50,88),(63,329)]

def row885 : List (Nat × Nat) := [(38,185),(50,88),(58,329)]

def row886 : List (Nat × Nat) := [(38,185),(50,88),(53,329)]

def row887 : List (Nat × Nat) := [(38,185),(48,88)]

def row888 : List (Nat × Nat) := [(40,82),(43,91)]

def row889 : List (Nat × Nat) := [(38,82)]

def row890 : List (Nat × Nat) := [(33,82)]

def rowsT14 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 40 then (bif Nat.ble j 19 then (bif Nat.ble j 9 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 6 then (bif Nat.ble j 5 then row0 else row0) else (bif Nat.ble j 7 then row0 else (bif Nat.ble j 8 then row0 else row0)))) else (bif Nat.ble j 14 then (bif Nat.ble j 11 then (bif Nat.ble j 10 then row0 else row0) else (bif Nat.ble j 12 then row0 else (bif Nat.ble j 13 then row0 else row0))) else (bif Nat.ble j 16 then (bif Nat.ble j 15 then row0 else row0) else (bif Nat.ble j 17 then row0 else (bif Nat.ble j 18 then row0 else row0))))) else (bif Nat.ble j 29 then (bif Nat.ble j 24 then (bif Nat.ble j 21 then (bif Nat.ble j 20 then row0 else row0) else (bif Nat.ble j 22 then row0 else (bif Nat.ble j 23 then row0 else row0))) else (bif Nat.ble j 26 then (bif Nat.ble j 25 then row0 else row0) else (bif Nat.ble j 27 then row0 else (bif Nat.ble j 28 then row0 else row0)))) else (bif Nat.ble j 34 then (bif Nat.ble j 31 then (bif Nat.ble j 30 then row0 else row0) else (bif Nat.ble j 32 then row0 else (bif Nat.ble j 33 then row0 else row0))) else (bif Nat.ble j 37 then (bif Nat.ble j 35 then row0 else (bif Nat.ble j 36 then row0 else row0)) else (bif Nat.ble j 38 then row0 else (bif Nat.ble j 39 then row0 else row0)))))) else (bif Nat.ble j 60 then (bif Nat.ble j 50 then (bif Nat.ble j 45 then (bif Nat.ble j 42 then (bif Nat.ble j 41 then row0 else row857) else (bif Nat.ble j 43 then row858 else (bif Nat.ble j 44 then row859 else row860))) else (bif Nat.ble j 47 then (bif Nat.ble j 46 then row861 else row862) else (bif Nat.ble j 48 then row863 else (bif Nat.ble j 49 then row864 else row865)))) else (bif Nat.ble j 55 then (bif Nat.ble j 52 then (bif Nat.ble j 51 then row866 else row867) else (bif Nat.ble j 53 then row868 else (bif Nat.ble j 54 then row869 else row870))) else (bif Nat.ble j 57 then (bif Nat.ble j 56 then row871 else row872) else (bif Nat.ble j 58 then row873 else (bif Nat.ble j 59 then row874 else row875))))) else (bif Nat.ble j 70 then (bif Nat.ble j 65 then (bif Nat.ble j 62 then (bif Nat.ble j 61 then row876 else row877) else (bif Nat.ble j 63 then row878 else (bif Nat.ble j 64 then row879 else row880))) else (bif Nat.ble j 67 then (bif Nat.ble j 66 then row881 else row882) else (bif Nat.ble j 68 then row883 else (bif Nat.ble j 69 then row884 else row885)))) else (bif Nat.ble j 75 then (bif Nat.ble j 72 then (bif Nat.ble j 71 then row886 else row887) else (bif Nat.ble j 73 then row888 else (bif Nat.ble j 74 then row889 else row890))) else (bif Nat.ble j 78 then (bif Nat.ble j 76 then row0 else (bif Nat.ble j 77 then row0 else row0)) else (bif Nat.ble j 79 then row0 else (bif Nat.ble j 80 then row0 else row0)))))))

def row891 : List (Nat × Nat) := [(41,813),(69,703),(85,236),(100,528),(115,112),(130,611),(146,326),(162,503),(174,403)]

def row892 : List (Nat × Nat) := [(41,813),(69,703),(85,236),(100,528),(115,112),(130,611),(146,326),(162,503),(169,403)]

def row893 : List (Nat × Nat) := [(41,813),(69,703),(85,236),(100,528),(115,112),(130,611),(146,326),(162,503),(164,403)]

def row894 : List (Nat × Nat) := [(41,813),(69,703),(85,236),(100,528),(115,112),(130,611),(146,326),(159,503)]

def row895 : List (Nat × Nat) := [(41,813),(69,703),(85,236),(100,528),(115,112),(130,611),(146,326),(154,503)]

def row896 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,390),(107,36),(122,350),(137,149),(149,73)]

def row897 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,390),(107,36),(122,350),(137,149),(144,73)]

def row898 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,390),(107,36),(122,350),(137,149),(139,73)]

def row899 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,390),(107,36),(122,350),(134,149)]

def row900 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,390),(107,36),(122,350),(129,149)]

def row901 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,131),(107,253),(122,523),(124,633)]

def row902 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,131),(107,253),(119,523)]

def row903 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,131),(107,253),(114,523)]

def row904 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,131),(107,253),(109,523)]

def row905 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,131),(104,253)]

def row906 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(99,270)]

def row907 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(94,270)]

def row908 : List (Nat × Nat) := [(36,109),(50,352),(77,52),(89,270)]

def row909 : List (Nat × Nat) := [(36,109),(50,352),(77,52),(84,270)]

def row910 : List (Nat × Nat) := [(36,109),(50,352),(77,52),(79,270)]

def row911 : List (Nat × Nat) := [(36,109),(50,352),(74,52)]

def row912 : List (Nat × Nat) := [(36,109),(50,352),(69,52)]

def row913 : List (Nat × Nat) := [(36,109),(50,352),(64,52)]

def row914 : List (Nat × Nat) := [(50,89),(59,329)]

def row915 : List (Nat × Nat) := [(50,89),(54,329)]

def row916 : List (Nat × Nat) := [(49,89)]

def row917 : List (Nat × Nat) := [(44,89)]

def row918 : List (Nat × Nat) := [(39,89)]

def row919 : List (Nat × Nat) := [(34,82)]

def rowsT15 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 39 then (bif Nat.ble j 19 then (bif Nat.ble j 9 then (bif Nat.ble j 4 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else (bif Nat.ble j 3 then row0 else row0))) else (bif Nat.ble j 6 then (bif Nat.ble j 5 then row0 else row0) else (bif Nat.ble j 7 then row0 else (bif Nat.ble j 8 then row0 else row0)))) else (bif Nat.ble j 14 then (bif Nat.ble j 11 then (bif Nat.ble j 10 then row0 else row0) else (bif Nat.ble j 12 then row0 else (bif Nat.ble j 13 then row0 else row0))) else (bif Nat.ble j 16 then (bif Nat.ble j 15 then row0 else row0) else (bif Nat.ble j 17 then row0 else (bif Nat.ble j 18 then row0 else row0))))) else (bif Nat.ble j 29 then (bif Nat.ble j 24 then (bif Nat.ble j 21 then (bif Nat.ble j 20 then row0 else row0) else (bif Nat.ble j 22 then row0 else (bif Nat.ble j 23 then row0 else row0))) else (bif Nat.ble j 26 then (bif Nat.ble j 25 then row0 else row0) else (bif Nat.ble j 27 then row0 else (bif Nat.ble j 28 then row0 else row0)))) else (bif Nat.ble j 34 then (bif Nat.ble j 31 then (bif Nat.ble j 30 then row0 else row0) else (bif Nat.ble j 32 then row0 else (bif Nat.ble j 33 then row0 else row0))) else (bif Nat.ble j 36 then (bif Nat.ble j 35 then row0 else row0) else (bif Nat.ble j 37 then row0 else (bif Nat.ble j 38 then row0 else row0)))))) else (bif Nat.ble j 59 then (bif Nat.ble j 49 then (bif Nat.ble j 44 then (bif Nat.ble j 41 then (bif Nat.ble j 40 then row0 else row0) else (bif Nat.ble j 42 then row0 else (bif Nat.ble j 43 then row0 else row0))) else (bif Nat.ble j 46 then (bif Nat.ble j 45 then row891 else row892) else (bif Nat.ble j 47 then row893 else (bif Nat.ble j 48 then row894 else row895)))) else (bif Nat.ble j 54 then (bif Nat.ble j 51 then (bif Nat.ble j 50 then row896 else row897) else (bif Nat.ble j 52 then row898 else (bif Nat.ble j 53 then row899 else row900))) else (bif Nat.ble j 56 then (bif Nat.ble j 55 then row901 else row902) else (bif Nat.ble j 57 then row903 else (bif Nat.ble j 58 then row904 else row905))))) else (bif Nat.ble j 69 then (bif Nat.ble j 64 then (bif Nat.ble j 61 then (bif Nat.ble j 60 then row906 else row907) else (bif Nat.ble j 62 then row908 else (bif Nat.ble j 63 then row909 else row910))) else (bif Nat.ble j 66 then (bif Nat.ble j 65 then row911 else row912) else (bif Nat.ble j 67 then row913 else (bif Nat.ble j 68 then row914 else row915)))) else (bif Nat.ble j 74 then (bif Nat.ble j 71 then (bif Nat.ble j 70 then row916 else row917) else (bif Nat.ble j 72 then row918 else (bif Nat.ble j 73 then row919 else row0))) else (bif Nat.ble j 76 then (bif Nat.ble j 75 then row0 else row0) else (bif Nat.ble j 77 then row0 else (bif Nat.ble j 78 then row0 else row0)))))))

def row920 : List (Nat × Nat) := [(41,813),(69,703),(85,236),(100,528),(115,112),(130,611),(146,326),(150,503)]

def row921 : List (Nat × Nat) := [(41,813),(69,703),(85,236),(100,528),(115,112),(130,611),(145,326)]

def row922 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,173),(107,444),(137,483),(140,73)]

def row923 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,173),(107,444),(135,483)]

def row924 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,173),(107,444),(130,483)]

def row925 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,173),(107,444),(125,483)]

def row926 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,173),(107,444),(120,38)]

def row927 : List (Nat × Nat) := [(47,671),(62,793),(77,615),(92,113),(107,311),(115,38)]

def row928 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,113),(107,311),(110,38)]

def row929 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,113),(105,311)]

def row930 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,113),(100,311)]

def row931 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(92,113),(95,311)]

def row932 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(90,270)]

def row933 : List (Nat × Nat) := [(33,614),(47,550),(62,467),(77,373),(85,270)]

def row934 : List (Nat × Nat) := [(36,109),(50,352),(77,52),(80,270)]

def row935 : List (Nat × Nat) := [(36,109),(50,352),(75,52)]

def row936 : List (Nat × Nat) := [(36,109),(50,352),(70,52)]

def row937 : List (Nat × Nat) := [(36,109),(50,352),(65,52)]

def row938 : List (Nat × Nat) := [(36,109),(50,352),(60,52)]

def row939 : List (Nat × Nat) := [(36,109),(50,352),(55,52)]

def row940 : List (Nat × Nat) := [(50,89)]

def row941 : List (Nat × Nat) := [(45,89)]

def row942 : List (Nat × Nat) := [(40,89)]

def row943 : List (Nat × Nat) := [(35,89)]

def row944 : List (Nat × Nat) := [(30,89)]

def rowsT16 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 38 then (bif Nat.ble j 18 then (bif Nat.ble j 8 then (bif Nat.ble j 3 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else row0)) else (bif Nat.ble j 5 then (bif Nat.ble j 4 then row0 else row0) else (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)))) else (bif Nat.ble j 13 then (bif Nat.ble j 10 then (bif Nat.ble j 9 then row0 else row0) else (bif Nat.ble j 11 then row0 else (bif Nat.ble j 12 then row0 else row0))) else (bif Nat.ble j 15 then (bif Nat.ble j 14 then row0 else row0) else (bif Nat.ble j 16 then row0 else (bif Nat.ble j 17 then row0 else row0))))) else (bif Nat.ble j 28 then (bif Nat.ble j 23 then (bif Nat.ble j 20 then (bif Nat.ble j 19 then row0 else row0) else (bif Nat.ble j 21 then row0 else (bif Nat.ble j 22 then row0 else row0))) else (bif Nat.ble j 25 then (bif Nat.ble j 24 then row0 else row0) else (bif Nat.ble j 26 then row0 else (bif Nat.ble j 27 then row0 else row0)))) else (bif Nat.ble j 33 then (bif Nat.ble j 30 then (bif Nat.ble j 29 then row0 else row0) else (bif Nat.ble j 31 then row0 else (bif Nat.ble j 32 then row0 else row0))) else (bif Nat.ble j 35 then (bif Nat.ble j 34 then row0 else row0) else (bif Nat.ble j 36 then row0 else (bif Nat.ble j 37 then row0 else row0)))))) else (bif Nat.ble j 58 then (bif Nat.ble j 48 then (bif Nat.ble j 43 then (bif Nat.ble j 40 then (bif Nat.ble j 39 then row0 else row0) else (bif Nat.ble j 41 then row0 else (bif Nat.ble j 42 then row0 else row0))) else (bif Nat.ble j 45 then (bif Nat.ble j 44 then row0 else row0) else (bif Nat.ble j 46 then row0 else (bif Nat.ble j 47 then row0 else row920)))) else (bif Nat.ble j 53 then (bif Nat.ble j 50 then (bif Nat.ble j 49 then row921 else row922) else (bif Nat.ble j 51 then row923 else (bif Nat.ble j 52 then row924 else row925))) else (bif Nat.ble j 55 then (bif Nat.ble j 54 then row926 else row927) else (bif Nat.ble j 56 then row928 else (bif Nat.ble j 57 then row929 else row930))))) else (bif Nat.ble j 68 then (bif Nat.ble j 63 then (bif Nat.ble j 60 then (bif Nat.ble j 59 then row931 else row932) else (bif Nat.ble j 61 then row933 else (bif Nat.ble j 62 then row934 else row935))) else (bif Nat.ble j 65 then (bif Nat.ble j 64 then row936 else row937) else (bif Nat.ble j 66 then row938 else (bif Nat.ble j 67 then row939 else row940)))) else (bif Nat.ble j 73 then (bif Nat.ble j 70 then (bif Nat.ble j 69 then row941 else row942) else (bif Nat.ble j 71 then row943 else (bif Nat.ble j 72 then row944 else row0))) else (bif Nat.ble j 75 then (bif Nat.ble j 74 then row0 else row0) else (bif Nat.ble j 76 then row0 else (bif Nat.ble j 77 then row0 else row0)))))))

def row945 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,173),(107,444),(126,483)]

def row946 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,173),(107,444),(121,483)]

def row947 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,173),(107,444),(116,483)]

def row948 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,173),(107,444),(111,38)]

def row949 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,113),(106,311)]

def row950 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,113),(101,311)]

def row951 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(77,507),(92,113),(96,311)]

def row952 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(77,507),(91,113)]

def row953 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(77,507),(86,113)]

def row954 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(77,507),(81,270)]

def row955 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(76,507)]

def row956 : List (Nat × Nat) := [(34,16),(46,353),(59,55),(71,195)]

def row957 : List (Nat × Nat) := [(34,16),(46,353),(59,55),(66,195)]

def row958 : List (Nat × Nat) := [(34,16),(46,353),(59,55),(61,195)]

def row959 : List (Nat × Nat) := [(34,16),(46,353),(56,55)]

def row960 : List (Nat × Nat) := [(34,16),(46,353),(51,55)]

def row961 : List (Nat × Nat) := [(46,613)]

def row962 : List (Nat × Nat) := [(41,613)]

def row963 : List (Nat × Nat) := [(36,613)]

def row964 : List (Nat × Nat) := [(31,613)]

def rowsT17 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 37 then (bif Nat.ble j 18 then (bif Nat.ble j 8 then (bif Nat.ble j 3 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else row0)) else (bif Nat.ble j 5 then (bif Nat.ble j 4 then row0 else row0) else (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)))) else (bif Nat.ble j 13 then (bif Nat.ble j 10 then (bif Nat.ble j 9 then row0 else row0) else (bif Nat.ble j 11 then row0 else (bif Nat.ble j 12 then row0 else row0))) else (bif Nat.ble j 15 then (bif Nat.ble j 14 then row0 else row0) else (bif Nat.ble j 16 then row0 else (bif Nat.ble j 17 then row0 else row0))))) else (bif Nat.ble j 27 then (bif Nat.ble j 22 then (bif Nat.ble j 20 then (bif Nat.ble j 19 then row0 else row0) else (bif Nat.ble j 21 then row0 else row0)) else (bif Nat.ble j 24 then (bif Nat.ble j 23 then row0 else row0) else (bif Nat.ble j 25 then row0 else (bif Nat.ble j 26 then row0 else row0)))) else (bif Nat.ble j 32 then (bif Nat.ble j 29 then (bif Nat.ble j 28 then row0 else row0) else (bif Nat.ble j 30 then row0 else (bif Nat.ble j 31 then row0 else row0))) else (bif Nat.ble j 34 then (bif Nat.ble j 33 then row0 else row0) else (bif Nat.ble j 35 then row0 else (bif Nat.ble j 36 then row0 else row0)))))) else (bif Nat.ble j 56 then (bif Nat.ble j 46 then (bif Nat.ble j 41 then (bif Nat.ble j 39 then (bif Nat.ble j 38 then row0 else row0) else (bif Nat.ble j 40 then row0 else row0)) else (bif Nat.ble j 43 then (bif Nat.ble j 42 then row0 else row0) else (bif Nat.ble j 44 then row0 else (bif Nat.ble j 45 then row0 else row0)))) else (bif Nat.ble j 51 then (bif Nat.ble j 48 then (bif Nat.ble j 47 then row0 else row0) else (bif Nat.ble j 49 then row0 else (bif Nat.ble j 50 then row0 else row945))) else (bif Nat.ble j 53 then (bif Nat.ble j 52 then row946 else row947) else (bif Nat.ble j 54 then row948 else (bif Nat.ble j 55 then row949 else row950))))) else (bif Nat.ble j 66 then (bif Nat.ble j 61 then (bif Nat.ble j 58 then (bif Nat.ble j 57 then row951 else row952) else (bif Nat.ble j 59 then row953 else (bif Nat.ble j 60 then row954 else row955))) else (bif Nat.ble j 63 then (bif Nat.ble j 62 then row956 else row957) else (bif Nat.ble j 64 then row958 else (bif Nat.ble j 65 then row959 else row960)))) else (bif Nat.ble j 71 then (bif Nat.ble j 68 then (bif Nat.ble j 67 then row961 else row962) else (bif Nat.ble j 69 then row963 else (bif Nat.ble j 70 then row964 else row0))) else (bif Nat.ble j 73 then (bif Nat.ble j 72 then row0 else row0) else (bif Nat.ble j 74 then row0 else (bif Nat.ble j 75 then row0 else row0)))))))

def row965 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,173),(102,444)]

def row966 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,74),(97,311)]

def row967 : List (Nat × Nat) := [(47,786),(62,704),(77,330),(92,74)]

def row968 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(77,507),(87,74)]

def row969 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(77,507),(82,74)]

def row970 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(77,507)]

def row971 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(72,507)]

def row972 : List (Nat × Nat) := [(33,153),(47,234),(62,697),(67,507)]

def row973 : List (Nat × Nat) := [(34,16),(46,353),(59,55),(62,195)]

def row974 : List (Nat × Nat) := [(34,16),(46,353),(57,55)]

def row975 : List (Nat × Nat) := [(34,16),(46,353),(52,55)]

def row976 : List (Nat × Nat) := [(34,16),(46,353),(47,55)]

def row977 : List (Nat × Nat) := [(34,16),(42,353)]

def row978 : List (Nat × Nat) := [(37,613)]

def row979 : List (Nat × Nat) := [(32,613)]

def row980 : List (Nat × Nat) := [(27,613)]

def rowsT18 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 36 then (bif Nat.ble j 17 then (bif Nat.ble j 8 then (bif Nat.ble j 3 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else row0)) else (bif Nat.ble j 5 then (bif Nat.ble j 4 then row0 else row0) else (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)))) else (bif Nat.ble j 12 then (bif Nat.ble j 10 then (bif Nat.ble j 9 then row0 else row0) else (bif Nat.ble j 11 then row0 else row0)) else (bif Nat.ble j 14 then (bif Nat.ble j 13 then row0 else row0) else (bif Nat.ble j 15 then row0 else (bif Nat.ble j 16 then row0 else row0))))) else (bif Nat.ble j 26 then (bif Nat.ble j 21 then (bif Nat.ble j 19 then (bif Nat.ble j 18 then row0 else row0) else (bif Nat.ble j 20 then row0 else row0)) else (bif Nat.ble j 23 then (bif Nat.ble j 22 then row0 else row0) else (bif Nat.ble j 24 then row0 else (bif Nat.ble j 25 then row0 else row0)))) else (bif Nat.ble j 31 then (bif Nat.ble j 28 then (bif Nat.ble j 27 then row0 else row0) else (bif Nat.ble j 29 then row0 else (bif Nat.ble j 30 then row0 else row0))) else (bif Nat.ble j 33 then (bif Nat.ble j 32 then row0 else row0) else (bif Nat.ble j 34 then row0 else (bif Nat.ble j 35 then row0 else row0)))))) else (bif Nat.ble j 55 then (bif Nat.ble j 45 then (bif Nat.ble j 40 then (bif Nat.ble j 38 then (bif Nat.ble j 37 then row0 else row0) else (bif Nat.ble j 39 then row0 else row0)) else (bif Nat.ble j 42 then (bif Nat.ble j 41 then row0 else row0) else (bif Nat.ble j 43 then row0 else (bif Nat.ble j 44 then row0 else row0)))) else (bif Nat.ble j 50 then (bif Nat.ble j 47 then (bif Nat.ble j 46 then row0 else row0) else (bif Nat.ble j 48 then row0 else (bif Nat.ble j 49 then row0 else row0))) else (bif Nat.ble j 52 then (bif Nat.ble j 51 then row0 else row0) else (bif Nat.ble j 53 then row0 else (bif Nat.ble j 54 then row965 else row966))))) else (bif Nat.ble j 64 then (bif Nat.ble j 59 then (bif Nat.ble j 57 then (bif Nat.ble j 56 then row967 else row968) else (bif Nat.ble j 58 then row969 else row970)) else (bif Nat.ble j 61 then (bif Nat.ble j 60 then row971 else row972) else (bif Nat.ble j 62 then row973 else (bif Nat.ble j 63 then row974 else row975)))) else (bif Nat.ble j 69 then (bif Nat.ble j 66 then (bif Nat.ble j 65 then row976 else row977) else (bif Nat.ble j 67 then row978 else (bif Nat.ble j 68 then row979 else row980))) else (bif Nat.ble j 71 then (bif Nat.ble j 70 then row0 else row0) else (bif Nat.ble j 72 then row0 else (bif Nat.ble j 73 then row0 else row0)))))))

def row981 : List (Nat × Nat) := [(33,506),(47,234),(62,19),(77,507),(78,74)]

def row982 : List (Nat × Nat) := [(33,506),(47,234),(62,19),(73,507)]

def row983 : List (Nat × Nat) := [(33,506),(47,234),(62,19),(68,507)]

def row984 : List (Nat × Nat) := [(33,506),(47,234),(62,19),(63,507)]

def row985 : List (Nat × Nat) := [(33,506),(47,234),(58,19)]

def row986 : List (Nat × Nat) := [(34,16),(46,353),(53,55)]

def row987 : List (Nat × Nat) := [(34,16),(46,353),(48,55)]

def row988 : List (Nat × Nat) := [(34,16),(43,353)]

def row989 : List (Nat × Nat) := [(34,16),(38,353)]

def row990 : List (Nat × Nat) := [(33,16)]

def row991 : List (Nat × Nat) := [(28,613)]

def rowsT19 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 35 then (bif Nat.ble j 17 then (bif Nat.ble j 8 then (bif Nat.ble j 3 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else row0)) else (bif Nat.ble j 5 then (bif Nat.ble j 4 then row0 else row0) else (bif Nat.ble j 6 then row0 else (bif Nat.ble j 7 then row0 else row0)))) else (bif Nat.ble j 12 then (bif Nat.ble j 10 then (bif Nat.ble j 9 then row0 else row0) else (bif Nat.ble j 11 then row0 else row0)) else (bif Nat.ble j 14 then (bif Nat.ble j 13 then row0 else row0) else (bif Nat.ble j 15 then row0 else (bif Nat.ble j 16 then row0 else row0))))) else (bif Nat.ble j 26 then (bif Nat.ble j 21 then (bif Nat.ble j 19 then (bif Nat.ble j 18 then row0 else row0) else (bif Nat.ble j 20 then row0 else row0)) else (bif Nat.ble j 23 then (bif Nat.ble j 22 then row0 else row0) else (bif Nat.ble j 24 then row0 else (bif Nat.ble j 25 then row0 else row0)))) else (bif Nat.ble j 30 then (bif Nat.ble j 28 then (bif Nat.ble j 27 then row0 else row0) else (bif Nat.ble j 29 then row0 else row0)) else (bif Nat.ble j 32 then (bif Nat.ble j 31 then row0 else row0) else (bif Nat.ble j 33 then row0 else (bif Nat.ble j 34 then row0 else row0)))))) else (bif Nat.ble j 53 then (bif Nat.ble j 44 then (bif Nat.ble j 39 then (bif Nat.ble j 37 then (bif Nat.ble j 36 then row0 else row0) else (bif Nat.ble j 38 then row0 else row0)) else (bif Nat.ble j 41 then (bif Nat.ble j 40 then row0 else row0) else (bif Nat.ble j 42 then row0 else (bif Nat.ble j 43 then row0 else row0)))) else (bif Nat.ble j 48 then (bif Nat.ble j 46 then (bif Nat.ble j 45 then row0 else row0) else (bif Nat.ble j 47 then row0 else row0)) else (bif Nat.ble j 50 then (bif Nat.ble j 49 then row0 else row0) else (bif Nat.ble j 51 then row0 else (bif Nat.ble j 52 then row0 else row0))))) else (bif Nat.ble j 62 then (bif Nat.ble j 57 then (bif Nat.ble j 55 then (bif Nat.ble j 54 then row0 else row0) else (bif Nat.ble j 56 then row0 else row981)) else (bif Nat.ble j 59 then (bif Nat.ble j 58 then row982 else row983) else (bif Nat.ble j 60 then row984 else (bif Nat.ble j 61 then row985 else row986)))) else (bif Nat.ble j 67 then (bif Nat.ble j 64 then (bif Nat.ble j 63 then row987 else row988) else (bif Nat.ble j 65 then row989 else (bif Nat.ble j 66 then row990 else row991))) else (bif Nat.ble j 69 then (bif Nat.ble j 68 then row0 else row0) else (bif Nat.ble j 70 then row0 else (bif Nat.ble j 71 then row0 else row0)))))))

def row992 : List (Nat × Nat) := [(33,506),(47,234),(54,19)]

def row993 : List (Nat × Nat) := [(33,506),(47,234),(49,19)]

def row994 : List (Nat × Nat) := [(44,134)]

def row995 : List (Nat × Nat) := [(39,134)]

def row996 : List (Nat × Nat) := [(34,134)]

def row997 : List (Nat × Nat) := [(29,134)]

def row998 : List (Nat × Nat) := [(24,134)]

def rowsT20 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 34 then (bif Nat.ble j 16 then (bif Nat.ble j 7 then (bif Nat.ble j 3 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else row0)) else (bif Nat.ble j 5 then (bif Nat.ble j 4 then row0 else row0) else (bif Nat.ble j 6 then row0 else row0))) else (bif Nat.ble j 11 then (bif Nat.ble j 9 then (bif Nat.ble j 8 then row0 else row0) else (bif Nat.ble j 10 then row0 else row0)) else (bif Nat.ble j 13 then (bif Nat.ble j 12 then row0 else row0) else (bif Nat.ble j 14 then row0 else (bif Nat.ble j 15 then row0 else row0))))) else (bif Nat.ble j 25 then (bif Nat.ble j 20 then (bif Nat.ble j 18 then (bif Nat.ble j 17 then row0 else row0) else (bif Nat.ble j 19 then row0 else row0)) else (bif Nat.ble j 22 then (bif Nat.ble j 21 then row0 else row0) else (bif Nat.ble j 23 then row0 else (bif Nat.ble j 24 then row0 else row0)))) else (bif Nat.ble j 29 then (bif Nat.ble j 27 then (bif Nat.ble j 26 then row0 else row0) else (bif Nat.ble j 28 then row0 else row0)) else (bif Nat.ble j 31 then (bif Nat.ble j 30 then row0 else row0) else (bif Nat.ble j 32 then row0 else (bif Nat.ble j 33 then row0 else row0)))))) else (bif Nat.ble j 52 then (bif Nat.ble j 43 then (bif Nat.ble j 38 then (bif Nat.ble j 36 then (bif Nat.ble j 35 then row0 else row0) else (bif Nat.ble j 37 then row0 else row0)) else (bif Nat.ble j 40 then (bif Nat.ble j 39 then row0 else row0) else (bif Nat.ble j 41 then row0 else (bif Nat.ble j 42 then row0 else row0)))) else (bif Nat.ble j 47 then (bif Nat.ble j 45 then (bif Nat.ble j 44 then row0 else row0) else (bif Nat.ble j 46 then row0 else row0)) else (bif Nat.ble j 49 then (bif Nat.ble j 48 then row0 else row0) else (bif Nat.ble j 50 then row0 else (bif Nat.ble j 51 then row0 else row0))))) else (bif Nat.ble j 61 then (bif Nat.ble j 56 then (bif Nat.ble j 54 then (bif Nat.ble j 53 then row0 else row0) else (bif Nat.ble j 55 then row0 else row0)) else (bif Nat.ble j 58 then (bif Nat.ble j 57 then row0 else row0) else (bif Nat.ble j 59 then row0 else (bif Nat.ble j 60 then row992 else row993)))) else (bif Nat.ble j 65 then (bif Nat.ble j 63 then (bif Nat.ble j 62 then row994 else row995) else (bif Nat.ble j 64 then row996 else row997)) else (bif Nat.ble j 67 then (bif Nat.ble j 66 then row998 else row0) else (bif Nat.ble j 68 then row0 else (bif Nat.ble j 69 then row0 else row0)))))))

def row999 : List (Nat × Nat) := [(30,134)]

def row1000 : List (Nat × Nat) := [(25,134)]

def rowsT21 (j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble j 34 then (bif Nat.ble j 16 then (bif Nat.ble j 7 then (bif Nat.ble j 3 then (bif Nat.ble j 1 then (bif Nat.ble j 0 then row0 else row0) else (bif Nat.ble j 2 then row0 else row0)) else (bif Nat.ble j 5 then (bif Nat.ble j 4 then row0 else row0) else (bif Nat.ble j 6 then row0 else row0))) else (bif Nat.ble j 11 then (bif Nat.ble j 9 then (bif Nat.ble j 8 then row0 else row0) else (bif Nat.ble j 10 then row0 else row0)) else (bif Nat.ble j 13 then (bif Nat.ble j 12 then row0 else row0) else (bif Nat.ble j 14 then row0 else (bif Nat.ble j 15 then row0 else row0))))) else (bif Nat.ble j 25 then (bif Nat.ble j 20 then (bif Nat.ble j 18 then (bif Nat.ble j 17 then row0 else row0) else (bif Nat.ble j 19 then row0 else row0)) else (bif Nat.ble j 22 then (bif Nat.ble j 21 then row0 else row0) else (bif Nat.ble j 23 then row0 else (bif Nat.ble j 24 then row0 else row0)))) else (bif Nat.ble j 29 then (bif Nat.ble j 27 then (bif Nat.ble j 26 then row0 else row0) else (bif Nat.ble j 28 then row0 else row0)) else (bif Nat.ble j 31 then (bif Nat.ble j 30 then row0 else row0) else (bif Nat.ble j 32 then row0 else (bif Nat.ble j 33 then row0 else row0)))))) else (bif Nat.ble j 51 then (bif Nat.ble j 42 then (bif Nat.ble j 38 then (bif Nat.ble j 36 then (bif Nat.ble j 35 then row0 else row0) else (bif Nat.ble j 37 then row0 else row0)) else (bif Nat.ble j 40 then (bif Nat.ble j 39 then row0 else row0) else (bif Nat.ble j 41 then row0 else row0))) else (bif Nat.ble j 46 then (bif Nat.ble j 44 then (bif Nat.ble j 43 then row0 else row0) else (bif Nat.ble j 45 then row0 else row0)) else (bif Nat.ble j 48 then (bif Nat.ble j 47 then row0 else row0) else (bif Nat.ble j 49 then row0 else (bif Nat.ble j 50 then row0 else row0))))) else (bif Nat.ble j 60 then (bif Nat.ble j 55 then (bif Nat.ble j 53 then (bif Nat.ble j 52 then row0 else row0) else (bif Nat.ble j 54 then row0 else row0)) else (bif Nat.ble j 57 then (bif Nat.ble j 56 then row0 else row0) else (bif Nat.ble j 58 then row0 else (bif Nat.ble j 59 then row0 else row0)))) else (bif Nat.ble j 64 then (bif Nat.ble j 62 then (bif Nat.ble j 61 then row0 else row0) else (bif Nat.ble j 63 then row999 else row1000)) else (bif Nat.ble j 66 then (bif Nat.ble j 65 then row0 else row0) else (bif Nat.ble j 67 then row0 else (bif Nat.ble j 68 then row0 else row0)))))))

def rowLookup (t j : Nat) : List (Nat × Nat) :=
  (bif Nat.ble t 10 then (bif Nat.ble t 5 then (bif Nat.ble t 2 then (bif Nat.ble t 1 then rowsT1 j else rowsT2 j) else (bif Nat.ble t 3 then rowsT3 j else (bif Nat.ble t 4 then rowsT4 j else rowsT5 j))) else (bif Nat.ble t 7 then (bif Nat.ble t 6 then rowsT6 j else rowsT7 j) else (bif Nat.ble t 8 then rowsT8 j else (bif Nat.ble t 9 then rowsT9 j else rowsT10 j)))) else (bif Nat.ble t 15 then (bif Nat.ble t 12 then (bif Nat.ble t 11 then rowsT11 j else rowsT12 j) else (bif Nat.ble t 13 then rowsT13 j else (bif Nat.ble t 14 then rowsT14 j else rowsT15 j))) else (bif Nat.ble t 18 then (bif Nat.ble t 16 then rowsT16 j else (bif Nat.ble t 17 then rowsT17 j else rowsT18 j)) else (bif Nat.ble t 19 then rowsT19 j else (bif Nat.ble t 20 then rowsT20 j else rowsT21 j)))))

theorem covered1 : checkT leafBounds rowLookup 1 = true := by decide +kernel

theorem covered2 : checkT leafBounds rowLookup 2 = true := by decide +kernel

theorem covered3 : checkT leafBounds rowLookup 3 = true := by decide +kernel

theorem covered4 : checkT leafBounds rowLookup 4 = true := by decide +kernel

theorem covered5 : checkT leafBounds rowLookup 5 = true := by decide +kernel

theorem covered6 : checkT leafBounds rowLookup 6 = true := by decide +kernel

theorem covered7 : checkT leafBounds rowLookup 7 = true := by decide +kernel

theorem covered8 : checkT leafBounds rowLookup 8 = true := by decide +kernel

theorem covered9 : checkT leafBounds rowLookup 9 = true := by decide +kernel

theorem covered10 : checkT leafBounds rowLookup 10 = true := by decide +kernel

theorem covered11 : checkT leafBounds rowLookup 11 = true := by decide +kernel

theorem covered12 : checkT leafBounds rowLookup 12 = true := by decide +kernel

theorem covered13 : checkT leafBounds rowLookup 13 = true := by decide +kernel

theorem covered14 : checkT leafBounds rowLookup 14 = true := by decide +kernel

theorem covered15 : checkT leafBounds rowLookup 15 = true := by decide +kernel

theorem covered16 : checkT leafBounds rowLookup 16 = true := by decide +kernel

theorem covered17 : checkT leafBounds rowLookup 17 = true := by decide +kernel

theorem covered18 : checkT leafBounds rowLookup 18 = true := by decide +kernel

theorem covered19 : checkT leafBounds rowLookup 19 = true := by decide +kernel

theorem covered20 : checkT leafBounds rowLookup 20 = true := by decide +kernel

theorem covered21 : checkT leafBounds rowLookup 21 = true := by decide +kernel

theorem all_covered {b j t : Nat} (ht : 1 ≤ t) (hj : 3*t ≤ j) (hb : j ≤ 2*b+t)
    (hw : b+5*j+9*t ≤ 534) (hp : persistent b j t = false) :
    ∃ tag, tag < 2295 ∧ Fits (leafBounds tag) b j t := by
  apply cover (rows := rowLookup) _ ht hj hb hw hp
  intro t ht he
  interval_cases t

  · exact covered1

  · exact covered2

  · exact covered3

  · exact covered4

  · exact covered5

  · exact covered6

  · exact covered7

  · exact covered8

  · exact covered9

  · exact covered10

  · exact covered11

  · exact covered12

  · exact covered13

  · exact covered14

  · exact covered15

  · exact covered16

  · exact covered17

  · exact covered18

  · exact covered19

  · exact covered20

  · exact covered21

end Koala6977.Low.Cover
