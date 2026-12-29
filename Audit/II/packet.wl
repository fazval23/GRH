ClearAll["Global`*"];
q = 18480; d = 9239; phi = EulerPhi[q];
packet = {1, 2, 258720, 258721, 258722, 794641, d^2};
b[n_] := phi MangoldtLambda[n] Boole[Mod[n,q]==1] (1-JacobiSymbol[n,d])-1;
coeff = b /@ packet;
w[t_] := (t-1/2)^3 (2-t)^3;
args = {{6/5+I/3,2/3},{9/8-4 I/3,-1/2},{7/6,0},{5/8+7 I/3,3/5}};
pair[{s_,u_}] := Module[{lhs,rhs,bracket},
  bracket[n_] := NIntegrate[w[n/p] (n/p)^(-1/2-I u) p^(-1/2) p^(1/2-s)/p,
                     {p,n/2,2 n},WorkingPrecision->55,AccuracyGoal->40];
  lhs = coeff.(bracket /@ packet);
  rhs = (coeff.packet^(-s)) NIntegrate[w[t] t^(s-1/2-I u)/t,
                  {t,1/2,2},WorkingPrecision->55,AccuracyGoal->40];
  {N[lhs,16],N[Abs[lhs-rhs],5],Abs[lhs-rhs]<10^-32}];
{PrimeQ[d],Mod[d,q]==q/2-1,coeff,pair /@ args}
