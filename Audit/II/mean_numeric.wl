ClearAll["Global`*"];
q=18480; d=9239; phi=EulerPhi[q]; off=1/17;
trial[p_]:=Module[{terms,nodes,estimate,closed,func},
  terms=Select[Table[{n,MangoldtLambda[n] (1-JacobiSymbol[n,d])},
    {n,q+1,p,q}],Last[#]!=0&];
  nodes=Join[{1},First/@terms,{p}];
  func[x_,j_]:=Total[(Last[#] (1/First[#]-1/x)&)/@Take[terms,j]]-Log[x]/phi-off;
  estimate=Sum[NIntegrate[Evaluate[func[x,j]],{x,nodes[[j+1]],nodes[[j+2]]},
      WorkingPrecision->60,AccuracyGoal->42,MaxRecursion->38],{j,0,Length[terms]}];
  closed=Total[(Last[#] (p/First[#]-1-Log[p/First[#]])&)/@terms]-
     (p (Log[p]-1)+1)/phi-off (p-1);
  {p,Length[terms],N[estimate,14],Abs[closed-estimate]<10^-30}];
z=5/8+7I/3; c=2/(phi z (1-z)); u=c/z;
mean[t_]:=u (Exp[z t]-1)+Conjugate[u] (Exp[Conjugate[z] t]-1);
ph[s_]:=c/(s-z)+Conjugate[c]/(s-Conjugate[z]);
lap[s_]:=Module[{val},
 val=NIntegrate[Evaluate[mean[t] Exp[-s t]],{t,0,Infinity},
  WorkingPrecision->50,AccuracyGoal->30,MaxRecursion->25];
 {s,N[val,14],Abs[val-ph[s]/s]<10^-24}];
mass[k_]:=Module[{len=2 Pi k/Im[z],num},
 num=NIntegrate[Evaluate[Re[mean[t]]^2 Exp[-2 Re[z] t]],{t,0,len},
  WorkingPrecision->45,AccuracyGoal->26];
 {k,N[num/len,14],Abs[num/len-2 Abs[u]^2]<10^-10}];
h=2^-30;
{trial[22 q],trial[44 q],lap[2+I],lap[3-I/2],mass[16],
 N[2 Abs[u]^2,14],N[u,14],Abs[h ph[z+h]/(z+h)-u]<10^-12}
