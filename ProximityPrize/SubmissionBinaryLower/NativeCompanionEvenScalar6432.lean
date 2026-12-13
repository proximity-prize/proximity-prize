import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowEven (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (even : (k+2*a)%4=0) :
    0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i := by

  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤i ∧ i≤1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian

  have low : 2*m≤2*k+4*i := by clear * - kd; omega
  have hard (heavy : θ-m < (m+1)/2) :
      θ-m-i-a=2*R ∧ (y+m+i-a≤4*g ∨ m+i+(m+1)/2-2*d-1≤6*g) := by
    have pol := p.polar heavy
    refine ⟨pol, ?_⟩
    have hq := p.second_wronskian
    have lead := p.leading_odd
    clear * - hq lead pol hθ ho
    by_cases pos : 0 < θ-(m+1)/2-a
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a)+1)/2) ≤ θ-(m+1)/2-a+1 := by
        clear * - pos; omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a)+1)/2 = 0 := by clear * - pos; omega
      rw [c] at lead
      omega

  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a ≤ 4*d+3*y+i := by clear * - fac hh; omega
  have dd : -2*i ≤ 2*d := by clear * - fee ha hi hy; omega
  have kk : m-2*i ≤ k := by clear * - kd; omega
  have pl := p.polar_lower
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have split (z : 0 < Z) :
      4*(Z-i) ≤ a-i+1-y ∨ (Z-i ≤ m ∧ (Z ≤ -R ∨ Z-i ≤ m-g)) ∨
      4*(Z-i) ≤ 2*m+a-h-2*i+1-y := by
    have hp := p.quartic
    have hz := p.denominator
    have hs := p.site
    have ft := p.fourth
    obtain ⟨u,v⟩ := p.second_companion z
    have z4 : 4*Z ≤ π₀+1-y := by omega
    have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by omega
    rcases cc with eq|eq|eq
    · left; omega
    · have ht : -m-i ≤ T := by omega
      right; left; omega
    · right; right; omega


  by_cases pos : 0<Z
  · rcases split pos with aa|⟨hz,hr|hg⟩|cc
    · clear * - aa hm kk fee ha hy hi even tiny fac ho
      grind (splits := 15) -ring
    · clear * - hz hr hm kk fee ha hy hi even rl hu ho
      grind (splits := 15) -ring
    · by_cases heavy : θ-m < (m+1)/2
      · obtain ⟨pp,u|u⟩ := hard heavy
        · clear * - hg pp u kk hu hθ ho ha g0 hi hy even
          grind (splits := 15) -ring
        · clear * - hg pp u kk hu hθ ho ha g0 hi hy even
          grind (splits := 15) -ring
      · have ni : i=1 → y=1 → 0<g := by
          intro i1 y1
          have e1 : e=1 := by have := p.site; omega
          have node := (at_node e1).1
          split at node <;> omega
        clear * - hg heavy kk hθ ho fee ha hi hy g0 even hm pos ni kd
        grind (splits := 25) -ring
    · clear * - cc hm kk fac hh fee ha hy hi even ho
      have bound : 2*Z ≤ m + 2*d + y - h + i := by omega
      have low : 0 ≤ 6*k+13*i+y-a%2 := by
        by_cases h : k+2*i=0 <;> omega
      omega
  · clear * - pos hm kk ha dd hi even ho hy; omega

set_option maxHeartbeats 3200000 in
theorem cutEven38 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0 ≤ Ex)
    (site : e=1 → i=0 → 0<a → 1 ≤ Ex) :
    0 ≤ 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex := by
  by_contra! bad
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have debt : 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex ≤ -4 := by
    clear * - even bad
    omega
  have shape : a=1 ∧ y=1 ∧ i=0 ∧ e=0 ∧ 0 ≤ d ∧ 12*Z=9*k+2+4*d := by
    have bill : 4*a+3*i-7*(a%2)+8*Ex-5*y ≤ -8 := by clear * - prior debt ho yy; omega
    have av : a=1 ∧ y=1 ∧ i=0 ∧ Ex=0 := by
      clear * - bill sy hy ex ha
      by_cases a0 : a=0 <;> omega
    have e0 : e=0 := by clear * - site sy av; omega
    clear * - debt prior av e0 ho yy even hf hh
    omega
  obtain ⟨av,yv,iv,ev,dv,zk⟩ := shape
  have hm := p.plane
  have km : m ≤ k := by have := p.determinant; clear * - this iv; omega
  have pk : 2 ≤ k := by clear * - even km hm av; omega
  have z : 0 < Z := by clear * - zk pk dv; omega
  have pol := p.polar
  have bound := p.polar_lower
  have hu := p.plane_upper
  have pc := p.parity37
  have hz := p.denominator
  have ft := p.fourth
  have hp := p.quartic
  have ht := p.wronskian
  obtain ⟨u,_⟩ := p.second_companion z
  have Rlo : -m-2 ≤ 4*R := by clear * - hu bound av iv hm; omega
  have Tlo : -m ≤ T := by clear * - hp hm iv ev av hf ho yy yv dv ft; omega
  have zm : Z+g ≤ m := by clear * - u Tlo Rlo hz gg zk pk km dv; omega
  have odd : m%2=1 := by
    have ps : 0<m := by clear * - zm g0 z; omega
    clear * - ps av pc iv ev
    by_cases v : 1<m <;> omega
  have heavy : θ-m < (m+1)/2 := by
    clear * - ht ho yy yv zm km zk pk odd even av g0
    omega
  clear * - heavy pol odd ht ho yy yv iv av
  omega

set_option maxHeartbeats 3200000 in
private theorem mainEven39 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0 ≤ Ex)
    (site : e=1 → i=0 → 0<a → 1 ≤ Ex) (tp : 0 ≤ T+k+3*i)
    (rt : (R+T)%2=0) (node : e=1 → y=(if 0<g then 1 else 0))
    (tally : 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex=0) :
    (a=1 ∧ i=1 ∧ k= -2 ∧ d=0 ∧ Z=1) ∨ (i=0 ∧
      (8≤k ∨ (k=0 ∧ a=0) ∨ (k=2 ∧ a=3) ∨ (k=4 ∧ a=0 ∧ 0<d) ∨ (k=6 ∧ a=3))) := by
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have hm := p.plane
  have hh0 := p.determinant
  have ht := p.wronskian
  have hz := p.denominator
  have k0 : m≤k+2*i := by clear * - hh0; omega
  have bill : 4*a+3*i-7*(a%2)+8*Ex-5*y≤0 := by clear * - tally prior ho yy; omega
  have ev : (a=0 ∧ i=0 ∧ Ex=0) ∨ (a=1 ∧ i=1 ∧ Ex=0) ∨
      (a=3 ∧ i=0 ∧ Ex=0) ∨ (a=1 ∧ i=0 ∧ Ex=1 ∧ y=1) := by
    clear * - bill sy hy ha ex tally even
    have ma : a=0 ∨ a=1 ∨ a=3 := by by_cases aa : a=0 <;> omega
    rcases ma with h|h|h <;> omega
  have pol := p.polar
  have bound := p.polar_lower
  have hu := p.plane_upper
  have ft := p.fourth
  have hp := p.quartic
  have Rlo : -m-2*i-2*a ≤ 4*R := by clear * - hu bound hm; omega
  have sec := p.second_wronskian
  have lead := p.leading_odd
  rcases ev with ⟨av,iv,xv⟩|⟨av,iv,xv⟩|⟨av,iv,xv⟩|⟨av,iv,xv,yv⟩
  · right
    refine ⟨iv,?_⟩
    by_contra! contra
    have shape : k=4 ∧ d=0 ∧ Z=3 := by
      clear * - av iv xv contra even tally ho yy hy hm k0 hf hh
      omega
    obtain ⟨u,_⟩ := p.second_companion (show 0<Z by omega)
    have mg : 3+g≤m := by clear * - shape u hp av iv sy hh0 hm Rlo gg hz ft hh k0; omega
    have heavy : θ-m < (m+1)/2 := by clear * - ht ho yy hy mg shape hm k0 iv; omega
    have r := pol heavy
    clear * - lead r ht ho yy gg hy av iv mg shape k0 sec g0 rt hu u tp hz
    omega
  · left
    refine ⟨av,iv,?_⟩
    have dv : 0≤d := by clear * - av iv ho hf yy hy hh; omega
    obtain ⟨u,_⟩ := p.second_companion (show 0<Z by clear * - dv even av iv xv tally k0 hm; omega)
    by_cases kk : k= -2
    · clear * - u kk dv tally av iv xv Rlo hm k0 hz gg g0 tp
      omega
    have zm : Z+g≤m+1 := by
      clear * - u dv kk tally even av iv xv Rlo hm k0 hz gg hp ft hh sy
      omega
    have odd : m%2=1 := by
      have pc := p.parity37
      clear * - pc zm tally av iv xv kk k0 hm sy even dv g0
      by_cases mo : 1<m <;> omega
    have heavy : θ-m < (m+1)/2 := by
      clear * - ht ho yy hy zm tally av iv xv kk k0 hm even odd dv g0
      omega
    have r := pol heavy
    clear * - lead r ht ho yy gg hy av iv xv zm k0 sec g0 tally kk even odd dv hm
    omega
  · right; clear * - av iv k0 hm even; omega
  · right
    refine ⟨iv,Or.inl ?_⟩
    by_contra! low
    have dv : 0≤d := by clear * - av iv ho hf yy yv hh; omega
    obtain ⟨u,_⟩ := p.second_companion (show 0<Z by clear * - dv even av iv xv tally k0 hm; omega)
    have zm : Z+g≤m := by clear * - u dv tally even av iv xv Rlo hm k0 hz gg hp ft hh sy; omega
    have e1 : e=1 := by
      by_contra ne
      have row := cutEven38 p g0 gg yy prior even 0 le_rfl (by intro en; exact False.elim (ne en))
      clear * - row tally xv
      omega
    have g1 : 0<g := by have v := node e1; clear * - v yv; split at v <;> omega
    have heavy : θ-m < (m+1)/2 := by
      clear * - ht ho yy hy zm tally av iv xv k0 hm even dv g1 yv
      omega
    have r := pol heavy
    clear * - lead r ht ho yy gg yv av iv xv zm k0 sec g0 tally even dv hm low rt u tp hz g1
    by_cases kv : k=6 <;> omega

set_option maxHeartbeats 3200000 in
theorem bothEven39 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0 ≤ Ex)
    (site : e=1 → i=0 → 0<a → 1 ≤ Ex) (tp : 0 ≤ T+k+3*i)
    (rt : (R+T)%2=0) (node : e=1 → y=(if 0<g then 1 else 0))
    (one : b=1 → a=1 → k= -2 → 0≤R) :
    let N := 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex
    0 ≤ N ∧ ((R-T)%4=0 → 0 ≤ 4*N+4*R+k+4*i+2*a-16*b) ∧
      (∀ U v : ℤ, 2*U=R-T → T+U-U%2 ≤ v → 0 ≤ 2*N+8*v+6*k+18*i+2*a) := by
  intro N
  have nn : 0≤N := cutEven38 p g0 gg yy prior even Ex ex site
  have pay : 0 ≤ 4*R+k+4*i+2*a := by
    have bound := p.polar_lower
    have hu := p.plane_upper
    have hm := p.plane
    have kd := p.determinant
    clear * - bound hu hm kd
    omega
  have sy := p.site
  have kd := p.determinant
  have hm := p.plane
  have rt0 : N=0 ∨ 4≤N := by unfold N; clear * - even nn; unfold N at nn; omega
  refine ⟨nn,?_,?_⟩
  · intro flat
    rcases rt0 with zero|pos
    · rcases mainEven39 p g0 gg yy bs prior even Ex ex site tp rt node zero with
        ⟨av,iv,kv,_,zv⟩|⟨iv,_⟩
      · by_cases ob : b=1
        · have rn := one ob av kv
          obtain ⟨u,_⟩ := p.second_companion (show 0<Z by omega)
          have hz := p.denominator
          clear * - ob av iv kv zv rn u gg hz g0 tp flat nn
          omega
        · clear * - bs iv ob pay nn; omega
      · clear * - bs iv pay nn; omega
    · clear * - pos pay sy bs; omega
  · intro U v uv bound
    rcases rt0 with zero|pos
    · have h := mainEven39 p g0 gg yy bs prior even Ex ex site tp rt node zero
      clear * - h pay tp uv bound nn
      rcases h with ⟨av,iv,kv,_,_⟩|⟨iv,lo|lo|lo|lo|lo⟩ <;> omega
    · clear * - pos pay tp uv bound kd hm; omega


set_option maxHeartbeats 1300000 in
theorem noDebt40 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (node : e=1 → y=(if 0<g then 1 else 0))
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q) :
    0 ≤ 45*k-60*Z+12*a+20*d-6*(a%2)+144*i := by
  by_contra! bad
  have en : e=1 := by
    by_contra miss
    have low := cutEven38 p g0 gg yy prior even 0 le_rfl (by intro eq; exact False.elim (miss eq))
    clear * - bad low; omega
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have debt : 45*k-60*Z+12*a+20*d-6*(a%2)+144*i ≤ -4 := by clear * - even bad; omega
  have bill : 4*a+3*i-7*(a%2)-5*y ≤ -8 := by clear * - prior debt ho yy; omega
  have av : a=1 ∧ y=1 ∧ i=0 := by
    clear * - bill sy hy ha
    by_cases aa : a=0 <;> omega
  have shape : 0 ≤ d ∧ 12*Z=9*k+2+4*d := by
    clear * - debt prior av ho yy even hf hh
    omega
  obtain ⟨av,yv,iv⟩ := av
  obtain ⟨dv,zk⟩ := shape
  have hm := p.plane
  have km : m ≤ k := by have := p.determinant; clear * - this iv; omega
  have pk : 2 ≤ k := by clear * - even km hm av; omega
  have z : 0 < Z := by clear * - zk pk dv; omega
  have bound := p.polar_lower
  have hu := p.plane_upper
  have hz := p.denominator
  have ft := p.fourth
  have hp := p.quartic
  have ht := p.wronskian
  obtain ⟨u,_⟩ := p.second_companion z
  have Rlo : -m-2 ≤ 4*R := by clear * - hu bound av iv hm; omega
  have Tlo : -m ≤ T := by clear * - hp hm iv en av hf ho yy yv dv ft; omega
  have zm : Z+g ≤ m := by clear * - u Tlo Rlo hz gg zk pk km dv; omega
  have gv : 0 < g := by have H := node en; clear * - H yv; split at H <;> omega
  have heavy : θ-m < (m+1)/2 := by
    clear * - ht ho yy yv zm km zk pk even av gv
    omega
  have pol := p.polar heavy
  have hq := p.second_wronskian
  have hg : m ≤ 4*g ∨ m+(m+1)/2-2*d ≤ 6*g := by
    clear * - sharp ht pol hq av yy gg ho yv iv en
    by_cases pos : 0 < θ-(m+1)/2-a-e+i <;> omega
  clear * - hg zm km zk dv
  omega

set_option maxHeartbeats 1200000 in
theorem even40 (p : Rows) (yy : y=j) (bs : 0 ≤ b ∧ b ≤ i)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (N : 0 ≤ 45*k-60*Z+12*a+20*d-6*(a%2)+144*i)
    (even : (k+2*a)%4=0) (tp : 0 ≤ T+k+3*i)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (U v : ℤ) (uv : 2*U=R-T) (bound : T+U-U%2≤v) :
    0 ≤ 42*k-48*Z+12*a+16*d-5*(a%2)+136*i-3*b+8*v := by
  by_contra! bad
  have ha := p.leading
  have hy : 0≤y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤i ∧ i≤1 := by have := p.site; omega
  have ho : o=2*d+y := by have := p.second_factor; omega
  have hm := p.plane
  have kd := p.determinant
  have kk : m-2*i≤k := by clear * - kd; omega
  have ka : 0≤k+2*a := by clear * - hm hi ha kk even; omega
  have rl : -m-2*i-2*a ≤ 4*R := by
    have hu := p.plane_upper
    have pl := p.polar_lower
    clear * - hu pl hm
    omega
  have rp : 0 ≤ 4*R+k+4*i+2*a := by clear * - kk rl; omega
  let L := 6*k+4*a+24*i+8*v
  let C := 18*k-24*Z+4*a+8*d+56*i
  have LL : L%8=0 := by unfold L; clear * - even; omega
  have CC : C%8=0 := by unfold C; clear * - even; omega
  have C0 : 0 ≤ C := by unfold C at CC ⊢; clear * - prior CC ho hy hi; omega
  have low : 4*R+k+4*i+2*a+4*(T+k+3*i)+k+2*a+8*i-8 ≤ L := by
    unfold L; clear * - uv bound; omega
  have small : 2*C+L<5*(a%2)+3*b := by unfold C L; clear * - bad; omega
  have cz : C=0 := by clear * - low rp tp small ka bs hi C0 CC; omega
  have lz : L ≤ 0 := by clear * - small cz LL bs hi; omega
  by_cases ii : i=1
  · have eq : k+2*a=0 ∧ 4*R+k+4*i+2*a=0 ∧ T+k+3*i=0 := by
      clear * - lz ii low rp tp ka; omega
    by_cases aa : a=0
    · have bo : b=1 := by clear * - bs ii aa small cz low rp tp ka; omega
      have u := boost bo aa
      clear * - u aa eq rl ii
      omega
    · unfold L at lz
      clear * - aa eq uv bound kk hm ii ha lz
      omega
  have iv : i=0 := by clear * - ii hi; omega
  by_cases az : a%2=0
  · have ln : L≤ -8 := by clear * - small LL bs iv az cz; omega
    unfold L at ln low
    clear * - ln iv uv bound rp tp kk hm ha ka low
    omega
  have av : 3≤a := by
    unfold C at cz
    clear * - cz N iv az
    omega
  unfold L at lz low
  clear * - av az low lz iv rp tp kk hm uv bound even
  omega

set_option maxHeartbeats 5500000 in
theorem fourth40 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (even : (k+2*a)%4=0) (tp : 0 ≤ T+k+3*i)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (node : e=1 → y=(if 0<g then 1 else 0))
    (one : b=1 → a=1 → k= -2 → 0≤R) (flat : (R-T)%4=0)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q) :
    0 ≤ 13*k-17*Z+5*a+5*d-5*(a%2)+44*i-4*b+R := by
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤i ∧ i≤e ∧ e≤1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hard (heavy : θ-m < (m+1)/2) :
      θ-m-i-a=2*R ∧ (y+m+i-a≤4*g ∨ m+e+(m+1)/2-2*d-1≤6*g) := by
    have pol := p.polar heavy
    refine ⟨pol, ?_⟩
    have hq := p.second_wronskian
    clear * - hq sharp pol hθ ho
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos; omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a-e+i)+1)/2 = 0 := by clear * - pos; omega
      rw [c] at sharp
      omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a ≤ 4*d+3*y+i := by clear * - fac hh; omega
  have dd : -2*i ≤ 2*d := by clear * - fee ha hi hy; omega
  have kk : m-2*i ≤ k := by clear * - kd; omega
  have pl := p.polar_lower
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have low : 0 ≤ k+2*i-m := by clear * - kk; omega
  by_contra! bad
  have cheap : 52*(k+2*i-m)+51*m+18*a+20*d+70*i-16*b-20*(a%2) < 68*Z := by
    clear * - bad rl
    omega
  have pos : 0 < Z := by
    clear * - cheap ha hm bs hi dd low fee hy even
    by_cases aa : a=0 <;> omega
  have hp := p.quartic
  have hz := p.denominator
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega
  have base (aa : a=0) : b ≤ k+2*i-m := by clear * - aa boost bs hi low; omega
  have only (iv : i=1) (kv : k= -2) (av : a=1) (bo : b=1) : False := by
    have rn := one bo av kv
    have tz : T= -1 ∧ Z=1 := by clear * - rn h1 hz tp g0 iv kv pos; omega
    have dn : 0≤d := by clear * - av fee hy hi; omega
    clear * - iv kv av bo rn flat tz dn bad
    omega
  have corner : ¬ (i=1 ∧ k= -2 ∧ a=1 ∧ b=1) := fun h => only h.1 h.2.1 h.2.2.1 h.2.2.2
  rcases cc with aa|mm|bb
  · have small : 52*(k+2*i-m)+51*m+19*i+a+20*d-20*(a%2)-16*b+17*y ≤ 16 := by
      clear * - cheap h4 aa; omega
    have dn : 0 ≤ d := by clear * - h4 aa pos fee hi hy ha; omega
    have shape : m=0 ∧ k+2*i=0 ∧ d≤1 := by clear * - low dn small hm hi bs ha hy; omega
    by_cases ia : i=0
    · have ka : k=0 := by clear * - shape ia; omega
      have av : a%2=0 := by clear * - ka even; omega
      have dz : d=0 ∧ y=0 := by clear * - av ia shape small bs dn hy ha; omega
      clear * - dz h4 aa pos fee ia; omega
    · have iv : i=1 := by clear * - ia hi; omega
      have kv : k= -2 := by clear * - shape iv; omega
      have az : a%2=1 := by clear * - even kv; omega
      have cap : a≤8 := by clear * - shape iv fee hy; omega
      clear * - cap h4 aa pos fee iv kv az ha hy shape dn bs rl bad corner
      by_cases ze : Z=1 <;> by_cases yy : y=0 <;> omega
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have zm : Z ≤ m+i := by clear * - mm h4 hi hy; omega
    have alt : Z ≤ -R ∨ Z+g ≤ m+i := by clear * - h1 tl hz; omega
    rcases alt with hr|hg
    · have small : 52*(k+2*i-m)+10*m+20*i+20*d-20*(a%2)-16*b < 0 := by
        clear * - cheap hr rl zm; omega
      have dn : 0 ≤ d := by
        by_contra! dn
        have aa : a=0 := by clear * - dn fee ha hi hy; omega
        have ff := base aa
        clear * - ff aa dd small low hm
        omega
      have shape : i=1 ∧ k= -2 ∧ m=0 ∧ b=1 ∧ d=0 ∧ a%2=1 := by
        clear * - small low bs hm hi even dn pos zm
        by_cases it : i=0 <;> omega
      have av : a=1 := by clear * - fee ha shape mm h4 pos hy hi; omega
      have rn := one shape.2.2.2.1 av shape.2.1
      clear * - rn hr pos
      omega
    · have bill : 26*(k+2*i-m)-8*m+10*a+10*d-10*(a%2)+2*i-8*b+34*g+2*R < 0 := by
        clear * - bad hg; omega
      have parity := p.parity37
      by_cases heavy : θ-m < (m+1)/2
      · obtain ⟨pol,f⟩ := hard heavy
        have cost : 26*(k+2*i-m)-9*m+9*a+12*d-10*(a%2)+i-8*b+36*g+y < 0 := by
          clear * - bill pol hθ ho; omega
        rcases f with f|f
        · have cheap : 26*(k+2*i-m)+12*d+10*y+10*i-8*b-10*(a%2) < 0 := by clear * - cost f; omega
          have shape : a=1 ∧ y=0 ∧ d=0 ∧ i=1 ∧ b=1 ∧ k+2*i=m := by
            clear * - cheap fee low hi hy ha bs
            by_cases ia : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;> omega
          clear * - shape parity hi hm even heavy hu
          by_cases mm : 1<m <;> omega
        · have cheap : 26*(k+2*i-m)+9*a-10*(a%2)+6*e+i-8*b+y ≤ 5 := by
            clear * - cost f; omega
          have shape : k+2*i=m ∧ a≤1 := by clear * - cheap low hi hy ha bs; omega
          have eg : e=1 → 0<g := by clear * - f heavy ho hθ hy; omega
          by_cases aa : a=0
          · have ff := base aa
            have ee : e=0 := by clear * - cheap ff aa shape hi hy; omega
            clear * - cost aa ff shape hi hy ee even pol hθ ho f
            omega
          · have av : a=1 := by clear * - shape aa ha; omega
            have nz : 0<m := by clear * - heavy hu; omega
            have odd : e=1 ∧ i=0 := by
              clear * - shape av even nz hi parity
              by_cases mm : 2<m <;> omega
            have y1 : y=1 := by rw [node odd.1,if_pos (eg odd.1)]
            clear * - cheap av odd y1 bs shape
            omega
      · have lo : (m+1)/2-i ≤ a+2*R := by clear * - heavy pl; omega
        have cheap : 26*(k+2*i-m)+9*a-10*(a%2)+i-8*b+24*g-5*y < 0 := by
          clear * - bill heavy lo hθ ho; omega
        have shape : k+2*i=m ∧ a≤1 ∧ g=0 := by clear * - cheap low hi hy ha bs g0; omega
        have ny : e=1 → y=0 := by intro eq; rw [node eq,if_neg (by clear * - shape; omega)]
        by_cases aa : a=0
        · have ff := base aa
          clear * - bill aa ff shape hi hy even lo heavy hθ ho ny
          by_cases ii : i=0 <;> omega
        · have av : a=1 := by clear * - shape aa ha; omega
          have iv : i=1 := by
            by_contra ne
            have iy : i=0 := by clear * - ne hi; omega
            have en : e=1 := by
              clear * - shape av even hi parity iy pos hg
              by_cases mm : 1<m <;> omega
            have y0 := ny en
            clear * - shape av iy y0 bill even lo heavy hθ ho bs
            omega
          have mm : m=0 ∧ i=1 ∧ b=1 := by
            clear * - shape av even hi parity cheap ny hm pos hg bs iv
            by_cases mm : 1<m <;> omega
          have rn := one mm.2.2 av (by clear * - mm shape; omega)
          clear * - rn flat tp bad mm shape av h1 hz pos hg fee ny hy hi bs ha
          omega
  · have small : 52*(k+2*i-m)+17*m+20*i+24*d+20*y-20*(a%2)-16*b < 0 := by
      have zc : 2*Z ≤ m+a+i-2*d-2*y := by clear * - bb h4 fac; omega
      clear * - cheap zc fee
      omega
    clear * - small hm hi hy bs fee ha low boost corner even
    by_cases aa : a=0 <;> by_cases yy : y=0 <;> omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
