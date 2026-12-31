Module[{a, b, r, c, t, h, energy, computed, controls, assumptions},
  assumptions = 0 < a <= b && r > a;
  c = r - a;
  energy = r^2/(2 b (r + b - a) (r + 2 b - a));
  computed = Integrate[(r (1 - Exp[-c t])/c)^2 Exp[-2 b t], {t, 0, Infinity},
      Assumptions -> assumptions];
  controls = {
    FullSimplify[computed == energy, assumptions],
    FullSimplify[2 b energy < 1, assumptions],
    FullSimplify[Limit[2 b energy, r -> Infinity] == 1, 0 < a <= b],
    FullSimplify[(energy /. b -> a) == r/(2 a (r + a)), r > a > 0],
    FullSimplify[Integrate[Exp[-b (t - h)] Exp[-b t], {t, h, Infinity},
      Assumptions -> b > 0 && h >= 0] == Exp[-b h]/(2 b), b > 0 && h >= 0]
  };
  {controls, Table[2 b energy /. {a -> 3/5, b -> 7/10, r -> k},
     {k, {1, 4, 16, 64}}]}
]
