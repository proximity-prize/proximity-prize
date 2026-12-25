import ProximityPrize.SubmissionBinaryLower.CpLift60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open Companion32
inductive Tag where
 | pa | pb | qa | qb | lg | ea | eb | tilt | ha | hb | four | eight
 | np | nq | nr | ns
def Tag.route:Tag→Route
 | .pa|.pb|.np => .product
 | .qa|.qb|.nr => .quotient
 | .ea|.eb => .even
 | .ha|.hb => .root41
 | .tilt => .tilt41
 | .four => .fourth
 | .eight => .eighth52
 | _ => .logarithm
def Tag.zero:Tag→Bool
 | .np|.nq|.nr|.ns=>false
 | _=>true
def Tag.limit (c:Tag) (b d m:ℤ):ℤ:=match c with
 | .ea => (m+b/4-d)/2
 | .eight => m+7
 | _ => 0
structure ULow (x y u z l:ℤ):Prop where
 a: -(u%2)≤l
 b:x-x%2≤l+u∨z-z%2≤l+u
 c:y-y%2≤l+u∨z-z%2≤l+u
structure GPay (g x y z v:ℤ):Prop where
 a:g-z-x%2≤v
 b:g-z+y-x-y%2≤v
structure Half (g h x y u z:ℤ):Prop where
 a:g%2=0
 b:h%2=0
 c:x%2=0
 d:y%2=0
 e:u%2=0
 f:z%2=0
def Tag.extra (c:Tag) (g h x y u z v l:ℤ):Prop:=match c with
 | .pa=>ULow x y u z l
 | .pb=>u%2=0
 | .qa|.nq=>h%2=0∧-((x+u)%2)≤l∧MixOrd g h x y u z l
 | .qb|.nr=>h%2=0∧(x+u)%2=0∧GPay g x y z v
 | .ea=>Half g h x y u z∧MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l
 | .eb=>Half g h x y u z∧g%4=0∧x%4=0∧y%4=0
 | .ha=>Half g h x y u z∧MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l∧
   -((x/2+u/2)%2)≤l
 | .hb=>Half g h x y u z∧(x+u)%4=0∧GPay (g/2) (x/2) (y/2) (z/2) (v/2)
 | .tilt=>Half g h x y u z∧g%4=0∧h%4=0∧-((y/2)%2)≤l∧x/2-x/2%2-y/2≤l∧-((u/2)%2)≤l
 | .four|.eight=>u%2=0
 | .ns=>Half g h x y u z
 | _=>True
structure Pick (c:Tag) (g h x y u z R T v l:ℤ):Prop where
 old:c.zero=true→c.route.point g (y-g+2*R) (x+2*R) R T v
 new:c.extra g h x y u z v l
 prod:c=.np→R+T-(R+T)%2≤v
 quo:c=.nr→g-g%2≤v
structure Choice (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ) (c:Tag) (v l:Q):Prop where
 same:c.zero=enabled
 vn:v≠0
 ln:l≠0
 vc:deg v≤c.route.cap (n/2+2*deg T) m (deg R)
 lc:deg l≤c.limit (n+2097152) d m
 point:∀ t:F,Pick c (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z)
  (ord t R) (ord t T) (ord t v) (ord t l)
 pb:c=.pb→deg v≤2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g)
def cap63 (c:Tag) (flag:Bool) (b d:ℤ):ℤ:=match c with
 | .four => if flag then max 0 ((b-4*d+28)/16) else 0
 | _ => 0
def detail63 (c:Tag) (flag:Bool) (g h x y u z v w:ℤ):Prop:=match c with
 | .eight => u%4=0 ∧ z%4=0
 | .four => u%4=0 ∧ z%4=0 ∧
    (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
     else g%8=0 ∧ x%8=0 ∧ y%8=0 ∧ ULow (x/4) (y/4) (u/4) (z/4) w)
 | .ha => if flag then ULow (x/2) (y/2) (u/2) (z/2) w
    else u%4=0 ∧ g-z+x-2*((x/2)%2)≤v ∧ g-z+y-2*((y/2)%2)≤v ∧ g-2*((z/2)%2)≤v
 | _ => True
def detail64 (c:Tag) (flag active:Bool) (g h x y u z v l w:ℤ):Prop:=match c with
 | .eight => u%4=0 ∧ z%4=0 ∧
    (if active then g-g%8≤l ∧
      (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
       else (x+u)%8=0 ∧ g-z-4*((x/4)%2)≤l ∧ g-z+y-x-4*((y/4)%2)≤l)
     else g%8=0)
 | _ => detail63 c flag g h x y u z v w
def Auxiliary63 (c:Tag) (g h x y u z v l:Q) (n d:ℤ):Prop:=
 ∃ (flag active:Bool) (w:Q),w≠0 ∧ deg w≤cap63 c flag (n+2097152) d ∧
  ∀ t:F,detail64 c flag active (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t v) (ord t l) (ord t w)
theorem plain63 {c:Tag} {g h x y u z v l:Q} {n d:ℤ}
 (ne:c≠.four ∧ c≠.eight ∧ c≠.ha):Auxiliary63 c g h x y u z v l n d:=by
 refine ⟨false,false,1,one_ne_zero,?_,?_⟩<;>cases c<;>simp_all [cap63,detail64,detail63,spatialDegree]
def Chosen (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ):Prop:=
 ∃ c v l,Auxiliary63 c g h x y u z v l n d ∧ Choice enabled g h x y u z R T n d m c v l
variable {g h x y u z:FractionRing F[X]}
theorem Quad.here (r:Quad g h x y u z) (t:F):
 Orders t g h x y u z (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z):=
 ⟨⟨r.gn,rfl⟩,⟨r.hn,rfl⟩,⟨r.xn,rfl⟩,⟨r.yn,rfl⟩,⟨r.un,rfl⟩,⟨r.zn,rfl⟩⟩
theorem Quad.liftO {g₁ h₁ x₁ y₁ u₁ z₁:Q}
 (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (t:F):
 let m:=ord t g
 let n:=ord t h
 let i:=ord t x
 let j:=ord t y
 let k:=ord t u
 let l:=ord t z
 Half m n i j k l∧Orders t g₁ h₁ x₁ y₁ u₁ z₁ (m/2) (n/2) (i/2) (j/2) (k/2) (l/2):=by
 simp only[ag,ah,ax,ay,au,az,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,
  ord_pow t s.yn,ord_pow t s.un,ord_pow t s.zn]
 constructor
 ·constructor<;>omega
 simpa using s.here t
