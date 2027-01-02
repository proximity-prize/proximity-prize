import ProximityPrize.SubmissionLower.FlowTileSum
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
namespace ahk.hJ4
def kvO(n:ℕ):ℚ:=(n:ℚ)/100000000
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
def kDo(f:Segment)(p:Point)(u z a T j k:ℕ):Bool:=
 let S:=100000000
 decide (f.A*k*S^2*T+(f.B+f.C)*((S^2+f.w^2)*T*k+2*f.w*S*(a*j+672*z))+
   3*f.C*(4*672*f.ρ*p.x*T+(S-f.ρ)*j*S*T) ≤
  p.d*672*S^2*T+(f.B+f.C)*2*f.w*S*(a*k+672*(u+215000))+9*f.C*f.ρ*k*S*T)
def kvL(f:Segment)(p:Point)(u z a T j:ℕ):Bool:=
 decide (p.y^2≤p.x*p.D∧p.d^3*100000000≤108*f.A*f.B*f.C*p.D) &&
  f.kDo p u z a T j 0 && f.kDo p u z a T j j
private def kEr(p:Point)(u s δ:ℕ):ℕ:=
 let ω:=u+170000
 let β:=(if u≤ s then u else δ)+170000
 p.x*ω^2+β*p.y*ω+β*170000*p.D
private def kEo(p:Point)(u s δ lo j:ℕ):Bool:=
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
  f.kvL f.left u z a T (l+1) && f.kvL f.right u z a T m &&
  (decide (100000000*(l+1)≤672*f.left.x∧100000000*m≤672*f.right.x) ||
   (kEo f.left u s δ lo (l+1) && kEo f.right u s δ lo m &&
    decide (kEr f.left u s δ≤kEr f.right u s δ)))
variable{f:Segment}{p:Point}{u s δ lo z a T j k l m:ℕ}
theorem kvG(ht:0<T)(hρ:f.ρ≤100000000)
  (h:f.kDo p u z a T j k=true):
  plane ((j:ℚ)/672) (kvO a/kvO T) ((kvO (u+215000)-kvO z)/kvO T)
   (kvO p.x) f.A f.B f.C (kvO f.ρ) (kvO f.w) ((k:ℚ)/672)≤(p.d:ℚ):=by
 simp only[kDo,decide_eq_true_eq] at h
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 rw[Nat.cast_add] at hq
 push_cast [Nat.cast_sub hρ] at hq
 unfold plane kvO
 push_cast
 have htq:(0:ℚ)<T:=by positivity
 field_simp
 linarith only[hq]
private def main(u s:ℕ):=min u s+170000
private def aux(u s δ:ℕ):=(if u≤ s then u else δ)+170000
private theorem kEs(u s:ℕ):
  min 1 ((kvO s+170000/100000000)/(kvO u+170000/100000000)) =
  (main u s:ℚ)/(u+170000):=by
 have ht:0<(u:ℚ)+170000:=by positivity
 unfold main kvO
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
private theorem kEn(u s δ:ℕ):
  (if kvO u≤kvO s then 1 else (kvO δ+170000/100000000)/(kvO u+170000/100000000)) =
  (aux u s δ:ℚ)/(u+170000):=by
 have hw:kvO u≤kvO s↔u≤ s:=by
  simp[kvO,div_le_div_iff_of_pos_right (show(0:ℚ)<100000000 by decide)]
 unfold aux
 simp only[hw]
 unfold kvO
 split<;>push_cast<;>field_simp<;>ring
private theorem kEp(u:ℕ):
  170000/100000000/(kvO u+170000/100000000)=170000/(u+170000:ℚ):=by
 unfold kvO
 field_simp
<;>ring
theorem kCa(u s:ℕ):min (kvO u) (kvO s)=kvO (min u s):=by
 have h:Monotone kvO:=by
  intro i j hij
  unfold kvO
  gcongr
 exact h.map_min.symm
private theorem kEq(hd:0<δ)(h:kEo p u s δ lo j=true):
  gate (kvO u) (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200)
   ((j:ℚ)/672) (kvO p.D) (kvO p.x) (kvO p.y):=by
 simp only[kEo,decide_eq_true_eq] at h
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 unfold gate
 dsimp only
 rw[kEs,kEn,kEp,kCa u s,kCa u δ]
 unfold kvO
 unfold main aux
 push_cast at hq ⊢
 have hdq:0<(δ:ℚ):=by positivity
 field_simp
 linarith only[hq]
private theorem ked{p q:Point}
  (h:kEr p u s δ≤kEr q u s δ):
  let β:=if kvO u≤kvO s then (1:ℚ)
   else (kvO δ+170000/100000000)/(kvO u+170000/100000000)
  let γ:=170000/100000000/(kvO u+170000/100000000)
  kvO p.x+β*kvO p.y+β*γ*kvO p.D≤kvO q.x+β*kvO q.y+β*γ*kvO q.D:=by
 unfold kEr at h
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 dsimp only
 rw[kEn,kEp]
 unfold aux kvO
 push_cast at hq ⊢
 field_simp
 linarith only[hq]
theorem kvx(h:100000000*j≤672*p.x):
  (j:ℚ)/672≤kvO p.x:=by
 have hq:=(Nat.cast_le (α:=ℚ)).mpr h
 push_cast at hq
 unfold kvO
 linarith
private theorem support_ok
  (ht:0<T)(h:0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000)
  (hc:(j:ℚ)/672≤kvO p.x ∨
   gate (kvO u) (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200)
    ((j:ℚ)/672) (kvO p.D) (kvO p.x) (kvO p.y))
  (hp:f.kvL p u z a T j=true):
  kvv (kvO u) (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200)
   ((j:ℚ)/672) (kvO (u+215000)) (kvO z) (kvO a) (kvO T)
   (kvO p.D) (kvO p.x) (kvO p.y) f.A f.B f.C (kvO f.ρ) (kvO f.w) p.d:=by
 simp only[kvL,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨hy,hp⟩,h0⟩,h1⟩:=hp
 obtain⟨ha,hb,hc',hρ⟩:=h
 refine⟨?_,?_,?_,hc,?_,?_,?_,?_,?_,?_,?_,kvG ht hρ h1,?_⟩
 · unfold kvO;positivity
 · unfold kvO;positivity
 · have he:=(Nat.cast_le (α:=ℚ)).mpr hy
   push_cast at he
   unfold kvO
   linarith only[he]
 · positivity
 · positivity
 · positivity
 · unfold kvO;positivity
 · have he:=(Nat.cast_le (α:=ℚ)).mpr hρ
   push_cast at he
   unfold kvO
   linarith only[he]
 · unfold kvO;positivity
 · simpa only[Nat.cast_zero,zero_div] using kvG ht hρ h0
 · have he:=(Nat.cast_le (α:=ℚ)).mpr hp
   push_cast at he
   unfold kvO
   linarith only[he]
theorem sound
  (hu:0<u)(hs:0<s)(hd:0<δ)(ht:0<T)(hl:l< m)
  (hf:f.good u s δ lo z a T l m=true):
  Span (kvO u) (kvO s) (kvO δ) (170000/100000000) ((lo:ℚ)/200)
   (kvO (u+215000)) (kvO z) (kvO a) (kvO T)
   (((l:ℚ)+1)/672) ((m:ℚ)/672)
   (kvO f.left.D) (kvO f.right.D) (kvO f.left.x) (kvO f.right.x)
   (kvO f.left.y) (kvO f.right.y) f.left.d f.right.d
   f.A f.B f.C (kvO f.ρ) (kvO f.w):=by
 simp only[good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
 obtain⟨⟨⟨h,h₀⟩,h₁⟩,hbranch⟩:=hf
 rw[←Nat.cast_one (R:=ℚ),←Nat.cast_add]
 refine⟨support_ok ht h ?_ h₀,support_ok ht h ?_ h₁,?_,by positivity,by positivity,?_⟩
 · rcases hbranch with h'|h'
   · exact Or.inl (kvx h'.1)
   exact Or.inr (kEq hd h'.1.1)
 · rcases hbranch with h'|h'
   · exact Or.inl (kvx h'.2)
   exact Or.inr (kEq hd h'.1.2)
 · gcongr
   omega
 rcases hbranch with h'|h'
 · exact Or.inl ⟨kvx h'.1,kvx h'.2⟩
 exact Or.inr ⟨kEq hd h'.1.1,kEq hd h'.1.2,ked h'.2⟩
end Segment
end ahk.hJ4
