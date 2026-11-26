if LoadPackage("SmallGrp") <> true then
    Error("The SmallGrp package is required");
fi;

CounterexampleElement := group -> First(Elements(group),
    x -> IsConjugate(group, x, x^-1) and x^2 <> One(group));

maxOrder := 32;
groups := AllSmallGroups([1 .. maxOrder]);
abelianGroups := Filtered(groups, IsAbelian);
if ForAny(abelianGroups, group -> CounterexampleElement(group) <> fail) then
    Error("Unexpected abelian counterexample");
fi;

Print("GAP ", GAPInfo.Version, ", SmallGrp ", PackageInfo("SmallGrp")[1].Version, "\n",
      "Abelian groups of orders 1..", maxOrder, "\n",
      "  SmallGroups entries visited = ", Length(groups), "\n",
      "  Groups examined = ", Length(abelianGroups), "\n",
      "  Elements examined = ", Sum(abelianGroups, Size), "\n",
      "  No counterexample found.\n\n");

first := PositionProperty(groups, group -> CounterexampleElement(group) <> fail);
s3 := SymmetricGroup(3);
if first = fail or IdGroup(groups[first]) <> IdGroup(s3) then
    Error("Expected the first unrestricted counterexample in S3");
fi;

x := CounterexampleElement(s3);
# OnPoints acts by x^g = g^-1 * x * g.
g := RepresentativeAction(s3, x, x^-1, OnPoints);
Assert(0, x^g = x^-1 and x^2 <> One(s3));
Print("All groups of orders 1..", maxOrder, " (stopping at the first witness)\n",
      "  Groups examined = ", first, "\n",
      "  SmallGroup(6, 1) is isomorphic to S3\n",
      "  x = ", x, ", g = ", g, "\n",
      "  x^g = ", x^g, " = x^-1\n",
      "  x^2 = ", x^2, " <> ", One(s3), "\n");

QUIT_GAP(0);
