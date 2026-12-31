import ProximityPrize.SubmissionLower.FlowTileSum
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
namespace Iris71.JointStep
def unitR(n:ℕ):ℚ:=(n:ℚ)/100000000
structure Point where
 x:ℕ
 y:ℕ
 D:ℕ
 d:ℕ
structure Segment where
 A:ℕ
 B:ℕ
 C:ℕ
 w:ℕ
 ρ:ℕ
 left:Point
 right:Point
namespace Segment
def planeAt(f:Segment)(p:Point)(u z a T j k:ℕ):Bool:=
 let S:=100000000
 decide (f.A*k*S^2*T+(f.B+f.C)*((S^2+f.w^2)*T*k+2*f.w*S*(a*j+672*z))+
   3*f.C*(4*672*f.ρ*p.x*T+(S-f.ρ)*j*S*T) ≤
  p.d*672*S^2*T+(f.B+f.C)*2*f.w*S*(a*k+672*(u+215000))+9*f.C*f.ρ*k*S*T)
def scaleAt(f:Segment)(p:Point)(u z a T j:ℕ):Bool:=
 decide (p.y^2≤p.x*p.D∧p.d^3*100000000≤108*f.A*f.B*f.C*p.D) &&
  f.planeAt p u z a T j 0 && f.planeAt p u z a T j j
private def lineAt(p:Point)(u s δ:ℕ):ℕ:=
 let ω:=u+170000
 let β:=(if u≤ s then u else δ)+170000
 p.x*ω^2+β*p.y*ω+β*170000*p.D
private def clockAt(p:Point)(u s δ lo j:ℕ):Bool:=
 let ω:=u+170000
 let α:=min u s+170000
 let β:=(if u≤ s then u else δ)+170000
 let S:=100000000
 let den:=200*S^2*δ
 let mass:=lo*u*min u s*min u δ
 decide (j*(S*ω^3+α*ω^2*p.x+α*β*ω*p.y+α*β*170000*p.D)*den ≤
  672*((ω^3*p.x+α*ω^2*p.y+α*β*ω*p.D)*den+S*ω^3*mass))
def good(f:Segment)(u s δ lo z a T l m:ℕ):Bool:=
 decide (0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000) &&
  f.scaleAt f.left u z a T (l+1) && f.scaleAt f.right u z a T m &&
  (decide (100000000*(l+1)≤672*f.left.x∧100000000*m≤672*f.right.x) ||
   (clockAt f.left u s δ lo (l+1) && clockAt f.right u s δ lo m &&
    decide (lineAt f.left u s δ≤lineAt f.right u s δ)))
variable{f:Segment}{p:Point}{u s δ lo z a T j k l m:ℕ}
theorem plane_ok(ht:0<T)(hρ:f.ρ≤100000000)
  (h:f.planeAt p u z a T j k=true):
  plane ((j:ℚ)/672) (unitR a/unitR T) ((unitR (u+215000)-unitR z)/unitR T)
   (unitR p.x) f.A f.B f.C (unitR f.ρ) (unitR f.w) ((k:ℚ)/672)≤(p.d:ℚ):=by
 simp only[planeAt,decide_eq_true_eq] at h
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 rw[Nat.cast_add] at hq
 push_cast [Nat.cast_sub hρ] at hq
 unfold plane unitR
 push_cast
 have htq:(0:ℚ)<T:=by positivity
 field_simp
 linarith only[hq]
private def main(u s:ℕ):=min u s+170000
private def aux(u s δ:ℕ):=(if u≤ s then u else δ)+170000
private theorem main_eq(u s:ℕ):
  min 1 ((unitR s+170000/100000000)/(unitR u+170000/100000000)) =
  (main u s:ℚ)/(u+170000):=by
 have ht:0<(u:ℚ)+170000:=by positivity
 unfold main unitR
 rcases le_total u s with h|h
 · rw[min_eq_left h,min_eq_left]
   · push_cast
     exact(div_self ht.ne').symm
   apply(le_div_iff₀ (by positivity)).2
   have h':(u:ℚ)≤ s:=by exact_mod_cast h
   linarith
 rw[min_eq_right h,min_eq_right]
 · push_cast
   field_simp
  <;>ring
 apply(div_le_iff₀ (by positivity)).2
 have h':(s:ℚ)≤u:=by exact_mod_cast h
 linarith
private theorem aux_eq(u s δ:ℕ):
  (if unitR u≤unitR s then 1 else (unitR δ+170000/100000000)/(unitR u+170000/100000000)) =
  (aux u s δ:ℚ)/(u+170000):=by
 have hw:unitR u≤unitR s↔u≤ s:=by
  simp[unitR,div_le_div_iff_of_pos_right (show(0:ℚ)<100000000 by decide)]
 unfold aux
 simp only[hw]
 unfold unitR
 split<;>push_cast<;>field_simp<;>ring
private theorem gamma_eq(u:ℕ):
  170000/100000000/(unitR u+170000/100000000)=170000/(u+170000:ℚ):=by
 unfold unitR
 field_simp
<;>ring
theorem rate_min(u s:ℕ):min (unitR u) (unitR s)=unitR (min u s):=by
 have h:Monotone unitR:=by
  intro i j hij
  unfold unitR
  gcongr
 exact h.map_min.symm
private theorem gate_ok(hd:0<δ)(h:clockAt p u s δ lo j=true):
  gate (unitR u) (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
   ((j:ℚ)/672) (unitR p.D) (unitR p.x) (unitR p.y):=by
 simp only[clockAt,decide_eq_true_eq] at h
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 unfold gate
 dsimp only
 rw[main_eq,aux_eq,gamma_eq,rate_min u s,rate_min u δ]
 unfold unitR
 unfold main aux
 push_cast at hq ⊢
 have hdq:0<(δ:ℚ):=by positivity
 field_simp
 linarith only[hq]
private theorem line_ok{p q:Point}
  (h:lineAt p u s δ≤lineAt q u s δ):
  let β:=if unitR u≤unitR s then (1:ℚ)
   else (unitR δ+170000/100000000)/(unitR u+170000/100000000)
  let γ:=170000/100000000/(unitR u+170000/100000000)
  unitR p.x+β*unitR p.y+β*γ*unitR p.D≤unitR q.x+β*unitR q.y+β*γ*unitR q.D:=by
 unfold lineAt at h
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 dsimp only
 rw[aux_eq,gamma_eq]
 unfold aux unitR
 push_cast at hq ⊢
 field_simp
 linarith only[hq]
theorem free_ok(h:100000000*j≤672*p.x):
  (j:ℚ)/672≤unitR p.x:=by
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 push_cast at hq
 unfold unitR
 linarith
private theorem support_ok
  (ht:0<T)(h:0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000)
  (hc:(j:ℚ)/672≤unitR p.x ∨
   gate (unitR u) (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
    ((j:ℚ)/672) (unitR p.D) (unitR p.x) (unitR p.y))
  (hp:f.scaleAt p u z a T j=true):
  SupportAt (unitR u) (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
   ((j:ℚ)/672) (unitR (u+215000)) (unitR z) (unitR a) (unitR T)
   (unitR p.D) (unitR p.x) (unitR p.y) f.A f.B f.C (unitR f.ρ) (unitR f.w) p.d:=by
 simp only[scaleAt,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨hy,hp⟩,h0⟩,h1⟩:=hp
 obtain⟨ha,hb,hc',hρ⟩:=h
 refine⟨?_,?_,?_,hc,?_,?_,?_,?_,?_,?_,?_,plane_ok ht hρ h1,?_⟩
 · unfold unitR;positivity
 · unfold unitR;positivity
 · have he:=(Nat.cast_le (α:=ℚ)).mpr hy
   push_cast at he
   unfold unitR
   linarith only[he]
 · positivity
 · positivity
 · positivity
 · unfold unitR;positivity
 · have he:=(Nat.cast_le (α:=ℚ)).mpr hρ
   push_cast at he
   unfold unitR
   linarith only[he]
 · unfold unitR;positivity
 · simpa only[Nat.cast_zero,zero_div] using plane_ok ht hρ h0
 · have he:=(Nat.cast_le (α:=ℚ)).mpr hp
   push_cast at he
   unfold unitR
   linarith only[he]
theorem sound
  (hu:0<u)(hs:0<s)(hd:0<δ)(ht:0<T)(hl:l< m)
  (hf:f.good u s δ lo z a T l m=true):
  Span (unitR u) (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
   (unitR (u+215000)) (unitR z) (unitR a) (unitR T)
   (((l:ℚ)+1)/672) ((m:ℚ)/672)
   (unitR f.left.D) (unitR f.right.D) (unitR f.left.x) (unitR f.right.x)
   (unitR f.left.y) (unitR f.right.y) f.left.d f.right.d
   f.A f.B f.C (unitR f.ρ) (unitR f.w):=by
 simp only[good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
 obtain⟨⟨⟨h,h₀⟩,h₁⟩,hbranch⟩:=hf
 rw[←Nat.cast_one (R:=ℚ),←Nat.cast_add]
 refine⟨support_ok ht h ?_ h₀,support_ok ht h ?_ h₁,?_,by positivity,by positivity,?_⟩
 · rcases hbranch with h'|h'
   · exact Or.inl (free_ok h'.1)
   exact Or.inr (gate_ok hd h'.1.1)
 · rcases hbranch with h'|h'
   · exact Or.inl (free_ok h'.2)
   exact Or.inr (gate_ok hd h'.1.2)
 · gcongr
   omega
 rcases hbranch with h'|h'
 · exact Or.inl ⟨free_ok h'.1,free_ok h'.2⟩
 exact Or.inr ⟨gate_ok hd h'.1.1,gate_ok hd h'.1.2,line_ok h'.2⟩
end Segment
end Iris71.JointStep
