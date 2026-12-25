import ProximityPrize.SubmissionBinaryLower.JRank65
import ProximityPrize.SubmissionBinaryLower.JBits65
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

/-- The only products with three distinct binary digits in their support.
All other products occupy at most two digits at these offsets. -/
def obstruction (a b c d f g h y l:F[X]):Prop:=
 (a*h+d)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))^2+(b*h+f)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))*(a^128*l^2+b^128*l+c^128)+(c*h+g)*(a^128*l^2+b^128*l+c^128)^2=0
variable {a b c d f g h y l:F[X]}
theorem folded65 (eq:obstruction a b c d f g h y l):
    (a*(a^2)^128)*(h*y^2*l^4)+
    (a*(b^2)^128)*(h*y^2*l^2)+
    (b*(a^2)^128)*(h*y*l^4)+
    (b*(b^2)^128)*(h*y*l^2)+
    (b*(a*f+b*d)^128)*(h*l*l^2)+
    (a*(c^2)^128)*(h*y^2)+
    (d*(a^2)^128)*(y^2*l^4)+
    (d*(b^2)^128)*(y^2*l^2)+
    (d*(c^2)^128)*(y^2*1)+
    (b*(c^2)^128)*(h*y)+
    (f*(a^2)^128)*(y*l^4)+
    (f*(b^2)^128)*(y*l^2)+
    (f*(c^2)^128)*(y*1)+
    (c*(a^2)^128)*(h*l^4)+
    (c*(b^2)^128)*(h*l^2)+
    (c*(c^2)^128)*(h*1)+
    (g*(a^2)^128)*(l^4)+
    (g*(b^2)^128)*(l^2)+
    (g*(c^2)^128)*(1)+
    (a*(d^2)^128)*(h*l^4)+
    (a*(f^2)^128)*(h*l^2)+
    (a*(g^2)^128)*(h*1)+
    (d*(d^2)^128)*(l^4*1)+
    (d*(f^2)^128)*(l^2*1)+
    (d*(g^2)^128)*(1*1)+
    (b*(a*d)^128)*(h*l^4)+
    (b*(a*g)^128)*(h*l^2)+
    (b*(b*f)^128)*(h*l^2)+
    (b*(b*g)^128)*(h*l)+
    (b*(c*d)^128)*(h*l^2)+
    (b*(c*f)^128)*(h*l)+
    (b*(c*g)^128)*(h*1)+
    (f*(a*d)^128)*(l^4*1)+
    (f*(a*g)^128)*(l^2*1)+
    (f*(b*f)^128)*(l^2*1)+
    (f*(b*g)^128)*(l*1)+
    (f*(c*d)^128)*(l^2*1)+
    (f*(c*f)^128)*(l*1)+
    (f*(c*g)^128)*(1*1)+
    (f*(a*f+b*d)^128)*(l*l^2)=0:=by
 unfold obstruction at eq
 rw[CharTwo.add_sq,mul_pow,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq] at eq
 have z:(a*f+b*d)^128=(a*f)^128+(b*d)^128:=add_pow_char_pow _ _ 2 7
 rw[z]
 linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) eq
theorem read65
 (ha:a.natDegree≤3)
 (hb:b.natDegree≤3)
 (hc:c.natDegree≤3)
 (hd:d.natDegree≤3)
 (hf:f.natDegree≤3)
 (hg:g.natDegree≤4) (sh:Sparse h) (sy:Sparse y) (sl:Sparse l)
 (eq:obstruction a b c d f g h y l)
 (m n i:ℕ) (cn:n≤3) (di:Digit i)
 (l0:(a*(a^2)^128).natDegree≤n+128*m)
 (l1:(a*(b^2)^128).natDegree≤n+128*m)
 (l2:(b*(a^2)^128).natDegree≤n+128*m)
 (l3:(b*(b^2)^128).natDegree≤n+128*m)
 (l4:(b*(a*f+b*d)^128).natDegree≤n+128*m)
 : (a*(a^2)^128).coeff (n+128*m)*(h*y^2*l^4).coeff i+
    (a*(b^2)^128).coeff (n+128*m)*(h*y^2*l^2).coeff i+
    (b*(a^2)^128).coeff (n+128*m)*(h*y*l^4).coeff i+
    (b*(b^2)^128).coeff (n+128*m)*(h*y*l^2).coeff i+
    (b*(a*f+b*d)^128).coeff (n+128*m)*(h*l*l^2).coeff i=0:=by
 have one:Sparse (1:F[X]):=sparse_small (by simp)
 have yy:Sparse (y^2):=sy.twist 1
 have ll:Sparse (l^2):=sl.twist 1
 have ll4:Sparse (l^4):=sl.twist 2
 have g0:=congrArg (fun u:F[X]=>u.coeff (n+128*m+i)) (folded65 eq)
 simp only[coeff_add,
  coeff_zero,
  extract3 ha sh yy ll4 (a^2) m n i cn di l0,
  extract3 ha sh yy ll (b^2) m n i cn di l1,
  extract3 hb sh sy ll4 (a^2) m n i cn di l2,
  extract3 hb sh sy ll (b^2) m n i cn di l3,
  extract3 hb sh sl ll (a*f+b*d) m n i cn di l4,
  dead2 ha sh yy (c^2) m n i cn di,
  dead2 hd yy ll4 (a^2) m n i cn di,
  dead2 hd yy ll (b^2) m n i cn di,
  dead2 hd yy one (c^2) m n i cn di,
  dead2 hb sh sy (c^2) m n i cn di,
  dead2 hf sy ll4 (a^2) m n i cn di,
  dead2 hf sy ll (b^2) m n i cn di,
  dead2 hf sy one (c^2) m n i cn di,
  dead2 hc sh ll4 (a^2) m n i cn di,
  dead2 hc sh ll (b^2) m n i cn di,
  dead2 hc sh one (c^2) m n i cn di,
  dead1 hg ll4 (a^2) m n i cn di,
  dead1 hg ll (b^2) m n i cn di,
  dead1 hg one (c^2) m n i cn di,
  dead2 ha sh ll4 (d^2) m n i cn di,
  dead2 ha sh ll (f^2) m n i cn di,
  dead2 ha sh one (g^2) m n i cn di,
  dead2 hd ll4 one (d^2) m n i cn di,
  dead2 hd ll one (f^2) m n i cn di,
  dead2 hd one one (g^2) m n i cn di,
  dead2 hb sh ll4 (a*d) m n i cn di,
  dead2 hb sh ll (a*g) m n i cn di,
  dead2 hb sh ll (b*f) m n i cn di,
  dead2 hb sh sl (b*g) m n i cn di,
  dead2 hb sh ll (c*d) m n i cn di,
  dead2 hb sh sl (c*f) m n i cn di,
  dead2 hb sh one (c*g) m n i cn di,
  dead2 hf ll4 one (a*d) m n i cn di,
  dead2 hf ll one (a*g) m n i cn di,
  dead2 hf ll one (b*f) m n i cn di,
  dead2 hf sl one (b*g) m n i cn di,
  dead2 hf ll one (c*d) m n i cn di,
  dead2 hf sl one (c*f) m n i cn di,
  dead2 hf one one (c*g) m n i cn di,
  dead2 hf sl ll (a*f+b*d) m n i cn di,add_zero] at g0
 exact g0
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
