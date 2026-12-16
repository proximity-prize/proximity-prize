import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e P : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem pole_far48 (gp : 0≤ G) (g0 : 0≤ g)
    (hm : 0≤ m) (mt : m≤2*θ) (wk : θ=o+2*g)
    (hi : 0≤ i ∧ i≤ e ∧ e≤1) (ha : 0≤ a) (hh : -i≤ h) (hj : j=0 ∨ j=1)
    (ho : o=2*d+j) (hk : 2*((m+1)/2)-2*i≤ k)
    (hZ : Z≤-G-T) (ht : T+k+3*i≥0)
    (cl : l≤2*m-θ+2*i)
    (ps : 0≤ P+d) (pd : d≤ P)
    (pp : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P)
    (fct : 2*o≤ a+h ∧ a+h≤2*o+1) (pq : (P+d)%2=0) (par : l%2=j)
    (polar : θ-m-i-a=2*R)
    (pa : o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2 ≤ d+2*G)
    (sharp : 0< g → m+i-e≤ a+2*(d+2*G))
    (fact : a+h=2*o+y) (nd : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (active : θ-m<(m+1)/2) :
    0 ≤ 4*k-l-4*Z+a+d-a%2+14*i+P := by
  by_contra! loss
  have force : 4*G+P+d+a-a%2<2*m-θ := by clear * - loss hZ ht cl; omega
  have apr : a%2≤ a := by clear * - ha; omega
  let δ := θ-(m+1)/2
  let L := (max 0 (δ-a)+1)/2
  let M := (max 0 (δ-h-i)+1)/2
  have d0 : 0≤δ := by unfold δ; clear * - mt; omega
  have base : m+i+j-a-2*L ≤ 4*G := by
    unfold L δ; clear * - pa wk ho polar; omega
  have alt : m+a-i-j-2*M ≤ 2*P+2*d := by
    unfold M δ; clear * - pp wk ho polar; omega
  have lim : 2*M ≤ δ+1 ∧ 2*M≤2*δ := by unfold M; clear * - hh d0; omega
  have bal : 4*d ≤ a+h-2*j := by clear * - fct ho; omega
  have ev : (m+i+j-a)%2=0 := by clear * - polar wk ho; omega
  have div : θ=(m+1)/2+δ := by unfold δ; omega
  have tighten : m+i-e ≤ a+2*d+4*G ∨ g=0 := by
    by_cases zero : g=0
    · exact .inr zero
    · have h := sharp (by omega)
      left; clear * - h; omega
  clear pa pp sharp
  by_cases big : δ≤ a
  · have l0 : L=0 := by unfold L; clear * - big; omega
    clear * - l0 div force ev hi hj base alt d0 lim apr pq ha
    grind (liaSteps := 1800) -ring
  · have l0 : 2*L≤δ-a+1 := by unfold L; clear * - big; omega
    by_cases zero : g=0
    · clear * - big wk ho zero force g0 base l0 pd apr div hi ha
      omega
    have ndg : 0< g := by clear * - g0 zero; omega
    have f1 : m+i-e≤ a+2*d+4*G := tighten.resolve_right zero
    have mh : 2*M ≤ δ-h-i+1 ∨ M=0 := by unfold M; clear * - δ h i; omega
    rcases mh with pos|none
    · have td : m+2*δ≤2*θ := by clear * - div; omega
      have h1 : e=1 := by
        have gap : 2*i+j+δ+1≤2*e+2*(a%2) := by
          linarith only [f1,force,alt,pos,bal,td]
        clear * - gap hi big ha hj; omega
      obtain ⟨y1,j1⟩ := nd h1
      rw [if_pos ndg] at y1
      have bal1 : 4*d+1 = a+h-2*j := by clear * - ho y1 fact; omega
      have v : j=0 ∧ a=1 ∧ δ=2 ∧ m%2=0 ∧ i=0 := by
        have gap : 2*i+j+2*θ-m-δ+2≤2*e+2*(a%2) := by
          linarith only [f1,force,alt,pos,bal1]
        clear * - gap hi big div ha hj h1; omega
      have z0 : G=0 := by clear * - v j1 gp; split at j1 <;> omega
      clear * - v l0 base z0 active div
      omega
    · have ce : a=0 ∧ i=0 ∧ j=0 ∧ m%2=0 ∧ 2*L=δ+1 ∧ 2*(P+d)=m := by
        clear * - l0 div force hi hj base alt d0 apr pq ha none
        omega
      clear * - ce ho wk div pq
      omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
