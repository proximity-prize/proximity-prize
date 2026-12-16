import ProximityPrize.SubmissionLower.Rebate88
import ProximityPrize.SubmissionLower.Chord88
import ProximityPrize.SubmissionLower.Fraction88
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)


inductive Grid89
 | leaf
 | left (p:ℕ) (l r:Grid89)
 | next (p:ℕ) (l r:Grid89)

def midPay89 (u a i b j:ℕ):Bool:=
  let z:Shape:=⟨a,i,0⟩
  let c:=u*Nat.min (dot floorV z) (dot tilted z)
  Nat.ble (direct ⟨b,j,0⟩ true) c &&
  Nat.ble (direct ⟨b,j,j/3⟩ false) c

def midCheck89 (u L M a i b j:ℕ) : Grid89→Bool
 | .leaf => decide (b+5*j<L ∨ M<a+5*i ∨ 3*b < i) ||
     midPay89 u a i (Nat.min b (M-5*i)) (Nat.min j ((M-a)/5))
 | .left p l r => midCheck89 u L M a i p j l && midCheck89 u L M (p+1) i b j r
 | .next p l r => midCheck89 u L M a i b p l && midCheck89 u L M a (p+1) b j r

theorem midApply89 {u L M:ℕ} (hu:0<u) (hl:L=norm89 u) (src:D.Source86 J) (all:D.AllOpen88 J u)
    {f:GenJets} (hf:Irreducible f) (hp:(shape4 f).b<K1.p)
    (lo:L≤weight f) (hi:weight f≤M)
    {a i b j:ℕ} {p:Grid89}
    (m1:a≤(shape4 f).b) (m2:i≤(shape4 f).j)
    (m3:(shape4 f).b≤b) (m4:(shape4 f).j≤j)
    (h:midCheck89 u L M a i b j p=true):
    D.fee88 f≤dot floorV (shape4 f) ∧ D.fee88 f≤dot tilted (shape4 f):=by
  induction p generalizing a i b j with
  | left z l r il ir =>
    rw [midCheck89,Bool.and_eq_true] at h
    rcases le_or_gt (shape4 f).b z with hy|hy
    · exact il m1 m2 hy m4 h.1
    exact ir hy m2 m3 m4 h.2
  | next z l r il ir =>
    rw [midCheck89,Bool.and_eq_true] at h
    rcases le_or_gt (shape4 f).j z with hy|hy
    · exact il m1 m2 m3 hy h.1
    exact ir m1 hy m3 m4 h.2
  | leaf =>
    have esc:=all.1 f hf hp (hl ▸ lo)
    obtain ⟨w1,w2⟩:=index_range f
    change L≤(shape4 f).b+5*(shape4 f).j at lo
    change (shape4 f).b+5*(shape4 f).j≤M at hi
    let B:=min b (M-5*i)
    let zj:=min j ((M-a)/5)
    rw [midCheck89,Bool.or_eq_true] at h
    rcases h with h|h
    · have h':=of_decide_eq_true h
      omega
    rw [midPay89,Bool.and_eq_true] at h
    have e:u*D.fee88 f ≤ u*Nat.min (dot floorV ⟨a,i,0⟩) (dot tilted ⟨a,i,0⟩):=by
      have c:u*D.fee88 f ≤ 1920*u*mass D.data D.T f:=by
        unfold fee88
        rw [←mul_assoc,mul_comm u]
      by_cases hz:(shape4 f).t=0
      · have d:=direct86 src hf hp esc (x:=⟨B,zj,0⟩) (by simp only [InBox,B,zj];omega)
        rw [decide_eq_true hz] at d
        exact c.trans (d.trans (Nat.ble_eq.mp h.1))
      have d:=direct86 src hf hp esc (x:=⟨B,zj,zj/3⟩) (by simp only [InBox,B,zj];omega)
      rw [decide_eq_false hz] at d
      exact c.trans (d.trans (Nat.ble_eq.mp h.2))
    have fin:=Nat.le_of_mul_le_mul_left e hu
    rw [Nat.min_eq_min] at fin
    have proceed (x:Shape):dot x ⟨a,i,0⟩ ≤ dot x (shape4 f):=
      dot_mono86 ⟨le_rfl,le_rfl,le_rfl⟩ ⟨m1,m2,Nat.zero_le _⟩
    exact ⟨(fin.trans (min_le_left _ _)).trans (proceed _),(fin.trans (min_le_right _ _)).trans (proceed _)⟩


def grid298:Grid89:=(.left 179 (.next 35 (.left 89 (.leaf) (.next 17 (.leaf) (.left 134 (.leaf) (.next 26 (.leaf) (.leaf))))) (.left 89 (.next 53 (.left 44 (.leaf) (.next 44 (.leaf) (.left 67 (.leaf) (.next 49 (.leaf) (.leaf))))) (.left 44 (.next 62 (.left 22 (.leaf) (.leaf)) (.left 22 (.next 67 (.left 11 (.leaf) (.next 65 (.leaf) (.leaf))) (.leaf)) (.next 67 (.left 33 (.next 65 (.leaf) (.leaf)) (.leaf)) (.leaf)))) (.next 62 (.left 67 (.next 58 (.leaf) (.leaf)) (.next 58 (.left 78 (.next 56 (.leaf) (.leaf)) (.next 56 (.left 84 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 53 (.left 134 (.next 44 (.left 112 (.leaf) (.next 40 (.leaf) (.leaf))) (.left 112 (.next 49 (.left 101 (.leaf) (.next 47 (.leaf) (.leaf))) (.left 101 (.next 51 (.left 95 (.leaf) (.leaf)) (.leaf)) (.next 51 (.left 107 (.left 104 (.next 50 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf)))) (.next 49 (.left 123 (.next 47 (.leaf) (.left 118 (.left 115 (.leaf) (.leaf)) (.leaf))) (.next 47 (.left 129 (.leaf) (.leaf)) (.leaf))) (.leaf)))) (.next 44 (.left 157 (.next 40 (.leaf) (.left 146 (.next 42 (.leaf) (.leaf)) (.next 42 (.left 152 (.leaf) (.leaf)) (.leaf)))) (.next 40 (.left 168 (.next 38 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 35 (.left 269 (.next 17 (.leaf) (.left 224 (.next 26 (.leaf) (.left 202 (.leaf) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok298 : midCheck89 298 335 359 0 0 359 71 grid298=true:=by decide +kernel

def grid320:Grid89:=(.left 186 (.next 37 (.left 93 (.leaf) (.next 18 (.leaf) (.left 140 (.leaf) (.next 28 (.leaf) (.left 163 (.leaf) (.leaf)))))) (.left 93 (.next 56 (.left 46 (.leaf) (.next 47 (.leaf) (.left 70 (.leaf) (.next 52 (.leaf) (.left 82 (.leaf) (.leaf)))))) (.left 46 (.next 65 (.left 23 (.leaf) (.next 61 (.leaf) (.leaf))) (.left 23 (.next 70 (.left 11 (.leaf) (.next 68 (.leaf) (.leaf))) (.leaf)) (.next 70 (.left 35 (.next 68 (.leaf) (.leaf)) (.leaf)) (.leaf)))) (.next 65 (.left 70 (.next 61 (.leaf) (.leaf)) (.next 61 (.left 82 (.next 59 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf)))) (.next 56 (.left 140 (.next 47 (.left 117 (.leaf) (.next 42 (.leaf) (.left 129 (.leaf) (.next 45 (.leaf) (.leaf))))) (.left 117 (.next 52 (.left 105 (.next 50 (.leaf) (.leaf)) (.next 50 (.leaf) (.left 111 (.leaf) (.left 114 (.leaf) (.leaf))))) (.left 105 (.next 54 (.left 99 (.leaf) (.left 102 (.leaf) (.leaf))) (.leaf)) (.leaf))) (.next 52 (.left 129 (.next 50 (.left 123 (.leaf) (.next 49 (.left 126 (.leaf) (.leaf)) (.leaf))) (.leaf)) (.leaf)) (.leaf)))) (.next 47 (.left 163 (.next 42 (.left 152 (.leaf) (.next 40 (.leaf) (.leaf))) (.left 152 (.next 45 (.left 146 (.next 44 (.leaf) (.leaf)) (.next 44 (.leaf) (.leaf))) (.leaf)) (.leaf))) (.leaf)) (.leaf))) (.leaf)))) (.next 37 (.left 279 (.next 18 (.leaf) (.left 233 (.next 28 (.leaf) (.left 210 (.next 33 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok320 : midCheck89 320 360 372 0 0 372 74 grid320=true:=by decide +kernel

def grid336:Grid89:=(.left 190 (.next 38 (.left 95 (.leaf) (.next 19 (.leaf) (.left 143 (.leaf) (.next 29 (.leaf) (.left 167 (.leaf) (.leaf)))))) (.left 95 (.next 57 (.left 47 (.leaf) (.next 48 (.leaf) (.left 71 (.leaf) (.next 53 (.leaf) (.left 83 (.leaf) (.next 55 (.leaf) (.leaf))))))) (.left 47 (.next 67 (.left 23 (.leaf) (.next 62 (.leaf) (.leaf))) (.left 23 (.next 72 (.left 11 (.leaf) (.next 70 (.leaf) (.leaf))) (.leaf)) (.next 72 (.left 35 (.leaf) (.leaf)) (.leaf)))) (.next 67 (.left 71 (.next 62 (.leaf) (.leaf)) (.next 62 (.left 83 (.leaf) (.leaf)) (.leaf))) (.leaf)))) (.next 57 (.left 143 (.next 48 (.left 119 (.leaf) (.next 43 (.leaf) (.left 131 (.leaf) (.next 46 (.leaf) (.left 137 (.leaf) (.left 140 (.leaf) (.next 47 (.leaf) (.leaf)))))))) (.left 119 (.next 53 (.left 107 (.leaf) (.next 51 (.left 113 (.leaf) (.leaf)) (.leaf))) (.left 107 (.next 55 (.left 101 (.leaf) (.leaf)) (.left 101 (.left 98 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.next 53 (.left 131 (.next 51 (.left 125 (.next 50 (.leaf) (.left 122 (.leaf) (.leaf))) (.next 50 (.leaf) (.leaf))) (.leaf)) (.leaf)) (.leaf)))) (.next 48 (.left 167 (.next 43 (.left 155 (.leaf) (.leaf)) (.left 155 (.next 46 (.left 149 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.next 43 (.left 179 (.next 41 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 38 (.left 286 (.next 19 (.leaf) (.left 238 (.next 29 (.leaf) (.left 214 (.next 34 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok336 : midCheck89 336 373 381 0 0 381 76 grid336=true:=by decide +kernel

def grid348:Grid89:=(.left 194 (.next 38 (.left 97 (.leaf) (.next 19 (.leaf) (.left 146 (.leaf) (.next 29 (.leaf) (.leaf))))) (.left 97 (.next 58 (.left 48 (.leaf) (.next 48 (.leaf) (.left 73 (.leaf) (.next 53 (.leaf) (.left 85 (.leaf) (.next 56 (.leaf) (.leaf))))))) (.left 48 (.next 68 (.left 24 (.leaf) (.next 63 (.leaf) (.leaf))) (.left 24 (.next 73 (.left 12 (.leaf) (.next 71 (.leaf) (.leaf))) (.leaf)) (.next 73 (.left 36 (.next 71 (.leaf) (.leaf)) (.leaf)) (.leaf)))) (.next 68 (.left 73 (.next 63 (.leaf) (.leaf)) (.next 63 (.left 85 (.leaf) (.next 61 (.left 91 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 58 (.left 146 (.next 48 (.left 122 (.leaf) (.next 43 (.leaf) (.left 134 (.leaf) (.next 46 (.leaf) (.left 140 (.leaf) (.leaf)))))) (.left 122 (.next 53 (.left 110 (.leaf) (.next 51 (.leaf) (.leaf))) (.left 110 (.next 56 (.left 104 (.leaf) (.leaf)) (.leaf)) (.next 56 (.left 116 (.next 55 (.left 113 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf)))) (.next 53 (.left 134 (.next 51 (.left 128 (.next 50 (.leaf) (.leaf)) (.next 50 (.leaf) (.left 131 (.leaf) (.leaf)))) (.leaf)) (.leaf)) (.leaf)))) (.next 48 (.left 170 (.next 43 (.leaf) (.left 158 (.next 46 (.leaf) (.left 152 (.left 149 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.next 43 (.left 182 (.next 41 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 38 (.left 291 (.next 19 (.leaf) (.left 243 (.next 29 (.leaf) (.left 219 (.leaf) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok348 : midCheck89 348 382 388 0 0 388 77 grid348=true:=by decide +kernel

def grid360:Grid89:=(.left 197 (.next 39 (.left 98 (.leaf) (.next 19 (.leaf) (.left 148 (.leaf) (.next 29 (.leaf) (.left 173 (.leaf) (.next 34 (.leaf) (.leaf))))))) (.left 98 (.next 59 (.left 49 (.leaf) (.next 49 (.leaf) (.left 74 (.leaf) (.next 54 (.leaf) (.left 86 (.leaf) (.leaf)))))) (.left 49 (.next 69 (.left 24 (.leaf) (.next 64 (.leaf) (.left 37 (.leaf) (.leaf)))) (.left 24 (.next 74 (.left 12 (.leaf) (.leaf)) (.leaf)) (.next 74 (.left 37 (.next 72 (.left 31 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf)))) (.next 69 (.left 74 (.next 64 (.leaf) (.left 62 (.next 67 (.leaf) (.leaf)) (.leaf))) (.next 64 (.left 86 (.next 62 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf)))) (.next 59 (.left 148 (.next 49 (.left 123 (.leaf) (.next 44 (.leaf) (.left 136 (.leaf) (.next 47 (.leaf) (.leaf))))) (.left 123 (.next 54 (.left 111 (.leaf) (.next 52 (.leaf) (.left 117 (.leaf) (.left 120 (.leaf) (.next 53 (.leaf) (.leaf)))))) (.left 111 (.next 57 (.left 105 (.leaf) (.next 56 (.leaf) (.leaf))) (.leaf)) (.next 57 (.left 117 (.leaf) (.leaf)) (.leaf)))) (.next 54 (.left 136 (.next 52 (.left 130 (.leaf) (.next 51 (.leaf) (.leaf))) (.left 130 (.left 127 (.next 53 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.next 52 (.left 142 (.next 51 (.left 139 (.next 50 (.leaf) (.leaf)) (.next 50 (.leaf) (.leaf))) (.leaf)) (.leaf)) (.leaf))) (.leaf)))) (.next 49 (.left 173 (.next 44 (.leaf) (.left 161 (.next 47 (.leaf) (.leaf)) (.leaf))) (.next 44 (.left 185 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 39 (.left 296 (.next 19 (.leaf) (.left 247 (.next 29 (.leaf) (.left 222 (.next 34 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok360 : midCheck89 360 389 395 0 0 395 79 grid360=true:=by decide +kernel

def grid369:Grid89:=(.left 200 (.next 40 (.left 100 (.leaf) (.next 20 (.leaf) (.left 150 (.leaf) (.next 30 (.leaf) (.left 175 (.leaf) (.next 35 (.leaf) (.leaf))))))) (.left 100 (.next 60 (.left 50 (.leaf) (.next 50 (.leaf) (.left 75 (.leaf) (.next 55 (.leaf) (.left 88 (.leaf) (.next 58 (.leaf) (.left 94 (.leaf) (.leaf)))))))) (.left 50 (.next 70 (.left 25 (.leaf) (.next 65 (.leaf) (.leaf))) (.left 25 (.next 75 (.left 12 (.leaf) (.next 73 (.leaf) (.left 19 (.leaf) (.leaf)))) (.leaf)) (.next 75 (.left 38 (.leaf) (.leaf)) (.leaf)))) (.next 70 (.left 75 (.next 65 (.leaf) (.leaf)) (.next 65 (.left 88 (.next 63 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf)))) (.next 60 (.left 150 (.next 50 (.left 125 (.leaf) (.next 45 (.leaf) (.left 138 (.leaf) (.next 48 (.leaf) (.leaf))))) (.left 125 (.next 55 (.left 113 (.leaf) (.next 53 (.leaf) (.left 119 (.leaf) (.leaf)))) (.left 113 (.next 58 (.left 107 (.leaf) (.next 57 (.left 110 (.leaf) (.leaf)) (.leaf))) (.leaf)) (.next 58 (.left 119 (.next 57 (.left 116 (.next 56 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf)) (.leaf)))) (.next 55 (.left 138 (.next 53 (.left 132 (.leaf) (.leaf)) (.left 132 (.left 129 (.leaf) (.leaf)) (.leaf))) (.next 53 (.left 144 (.next 52 (.left 141 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf))) (.leaf)))) (.next 50 (.left 175 (.next 45 (.left 163 (.leaf) (.next 43 (.leaf) (.leaf))) (.left 163 (.next 48 (.left 157 (.leaf) (.next 47 (.leaf) (.leaf))) (.leaf)) (.leaf))) (.leaf)) (.leaf))) (.leaf)))) (.next 40 (.left 300 (.next 20 (.leaf) (.left 250 (.next 30 (.leaf) (.left 225 (.next 35 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok369 : midCheck89 369 396 400 0 0 400 80 grid369=true:=by decide +kernel

def grid379:Grid89:=(.left 202 (.next 40 (.left 101 (.leaf) (.next 20 (.leaf) (.left 152 (.leaf) (.next 30 (.leaf) (.left 177 (.leaf) (.leaf)))))) (.left 101 (.next 61 (.left 50 (.leaf) (.next 51 (.leaf) (.left 76 (.leaf) (.next 56 (.leaf) (.left 89 (.leaf) (.next 59 (.leaf) (.leaf))))))) (.left 50 (.next 71 (.left 25 (.leaf) (.next 66 (.leaf) (.leaf))) (.left 25 (.next 76 (.left 12 (.leaf) (.next 74 (.leaf) (.leaf))) (.leaf)) (.next 76 (.left 38 (.next 74 (.leaf) (.leaf)) (.leaf)) (.leaf)))) (.next 71 (.left 76 (.next 66 (.leaf) (.leaf)) (.next 66 (.left 89 (.leaf) (.leaf)) (.leaf))) (.leaf)))) (.next 61 (.left 152 (.next 51 (.left 127 (.leaf) (.next 46 (.leaf) (.left 140 (.leaf) (.next 49 (.leaf) (.left 146 (.leaf) (.left 149 (.leaf) (.next 50 (.leaf) (.leaf)))))))) (.left 127 (.next 56 (.left 114 (.leaf) (.next 54 (.leaf) (.leaf))) (.left 114 (.next 59 (.left 108 (.leaf) (.leaf)) (.leaf)) (.next 59 (.left 121 (.next 58 (.left 118 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf)))) (.next 56 (.left 140 (.next 54 (.left 134 (.next 53 (.leaf) (.left 131 (.leaf) (.leaf))) (.next 53 (.leaf) (.leaf))) (.leaf)) (.leaf)) (.leaf)))) (.next 51 (.left 177 (.next 46 (.left 165 (.leaf) (.next 43 (.leaf) (.leaf))) (.left 165 (.next 49 (.left 159 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.next 46 (.left 190 (.next 43 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 40 (.left 304 (.next 20 (.leaf) (.left 253 (.next 30 (.leaf) (.left 228 (.next 35 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok379 : midCheck89 379 401 405 0 0 405 81 grid379=true:=by decide +kernel

def grid389:Grid89:=(.left 205 (.next 41 (.left 102 (.leaf) (.next 20 (.leaf) (.left 154 (.leaf) (.next 31 (.leaf) (.left 180 (.leaf) (.leaf)))))) (.left 102 (.next 62 (.left 51 (.leaf) (.next 52 (.leaf) (.left 77 (.leaf) (.next 57 (.leaf) (.left 90 (.leaf) (.leaf)))))) (.left 51 (.next 72 (.left 25 (.leaf) (.next 67 (.leaf) (.left 38 (.leaf) (.leaf)))) (.left 25 (.next 77 (.left 12 (.leaf) (.leaf)) (.leaf)) (.next 77 (.left 38 (.next 75 (.left 32 (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf)))) (.next 72 (.left 77 (.next 67 (.leaf) (.leaf)) (.next 67 (.left 90 (.next 65 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf)))) (.next 62 (.left 154 (.next 52 (.left 128 (.leaf) (.next 47 (.leaf) (.left 141 (.leaf) (.next 50 (.leaf) (.left 148 (.leaf) (.leaf)))))) (.left 128 (.next 57 (.left 115 (.leaf) (.next 55 (.leaf) (.left 122 (.left 119 (.leaf) (.leaf)) (.left 125 (.next 56 (.leaf) (.leaf)) (.next 56 (.leaf) (.leaf)))))) (.left 115 (.next 60 (.left 109 (.next 59 (.leaf) (.leaf)) (.next 59 (.leaf) (.leaf))) (.leaf)) (.leaf))) (.next 57 (.left 141 (.next 55 (.left 135 (.next 54 (.leaf) (.leaf)) (.next 54 (.left 138 (.next 53 (.leaf) (.leaf)) (.next 53 (.leaf) (.left 140 (.leaf) (.leaf)))) (.leaf))) (.leaf)) (.leaf)) (.leaf)))) (.next 52 (.left 180 (.next 47 (.left 167 (.leaf) (.leaf)) (.left 167 (.next 50 (.leaf) (.leaf)) (.leaf))) (.next 47 (.left 193 (.next 44 (.leaf) (.leaf)) (.leaf)) (.leaf))) (.leaf))) (.leaf)))) (.next 41 (.left 308 (.next 20 (.leaf) (.left 257 (.next 31 (.leaf) (.left 231 (.next 36 (.leaf) (.leaf)) (.leaf))) (.leaf))) (.leaf)) (.leaf)))

set_option maxHeartbeats 14000000 in
theorem ok389 : midCheck89 389 406 411 0 0 411 82 grid389=true:=by decide +kernel

theorem climb93 {u:ℕ} (src:D.Source86 J) (all:D.AllOpen88 J u)
    {f:GenJets} (hf:Irreducible f) (hp:(shape4 f).b<K1.p)
    (lo:norm89 u≤weight f) (hi:weight f<norm89 (u+1)):
    D.fee88 f≤dot floorV (shape4 f) ∧ D.fee88 f≤dot tilted (shape4 f):=by
  change norm89 u≤(shape4 f).b+5*(shape4 f).j at lo
  change (shape4 f).b+5*(shape4 f).j<norm89 (u+1) at hi
  by_cases q298:u=298
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok298
    all_goals change (shape4 f).b+5*(shape4 f).j<360 at hi;try unfold weight
    all_goals omega
  by_cases q320:u=320
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok320
    all_goals change (shape4 f).b+5*(shape4 f).j<373 at hi;try unfold weight
    all_goals omega
  by_cases q336:u=336
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok336
    all_goals change (shape4 f).b+5*(shape4 f).j<382 at hi;try unfold weight
    all_goals omega
  by_cases q348:u=348
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok348
    all_goals change (shape4 f).b+5*(shape4 f).j<389 at hi;try unfold weight
    all_goals omega
  by_cases q360:u=360
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok360
    all_goals change (shape4 f).b+5*(shape4 f).j<396 at hi;try unfold weight
    all_goals omega
  by_cases q369:u=369
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok369
    all_goals change (shape4 f).b+5*(shape4 f).j<401 at hi;try unfold weight
    all_goals omega
  by_cases q379:u=379
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok379
    all_goals change (shape4 f).b+5*(shape4 f).j<406 at hi;try unfold weight
    all_goals omega
  by_cases q389:u=389
  · subst u
    refine midApply89 (by decide) rfl src all hf hp lo ?_ (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ok389
    all_goals change (shape4 f).b+5*(shape4 f).j<412 at hi;try unfold weight
    all_goals omega
  unfold norm89 at lo hi
  split_ifs at lo hi <;>omega

end Retained
end
end Koala6979.Proof07
