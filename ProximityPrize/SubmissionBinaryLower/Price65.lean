import ProximityPrize.SubmissionBinaryLower.Price60
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
def gap65 (x:ℕ→ℚ):ℚ:=9*x 1-(x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176)-10*(2*x 1-x 8-x 9)
structure Price65 (R t n m v db dt du ix back:ℚ):Prop where
 span:3*(db+dt+ix)+2*(n+dt)≤29100
 few:n≤10700
 unit:db=0→dt=0→du=0→ix=0→337132128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v≤0
 work:∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -336332128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   -336332128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g+100000*(R-53000)≤0 →
   1366675078475392-4398268400*t-80038480*back-4242926921*n-5673945640*m+5315269879*v-3379257800*db-1284463680*dt+4478306880*du-6403078400*ix-17925472081*j-10000000000*l+4800000000*g<0 ∧
   -1763724921524608+3601731600*t-80038480*back+9757073079*n+34526054360*m+12915269879*v-3379257800*db-6883309280*dt-3521693120*du+8003848000*ix-10525472081*j≤0 ∧
   -452717600000+900000*t-20000*back+1100000*n+3550250*m+8200000*v-2000000*db-1720000*dt-880000*du+2000000*ix-2580250*j≤0

theorem Price60.extend65 {R t n m v db dt du ix back:ℚ} (p:Price60 t n m v db dt du ix back):
 Price65 R t n m v db dt du ix back:=
 ⟨p.span,p.few,p.unit,fun j l g a b c d e f h i _=>p.work j l g a b c d e f h i⟩
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
