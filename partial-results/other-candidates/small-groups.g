# Run in a scratch directory with GAP 4.14 and SmallGrp and AutPGrp available.
LoadPackage("smallgrp");;
LoadPackage("autpgrp");;
SizeScreen([1000, 100000]);;

WriteGroup := function(n, id)
  local G, els, pos, mons, gens, autos, path, out, abelian;
  G := SmallGroup(n,id);
  if IsAbelian(G) then abelian := 1; else abelian := 0; fi;
  if n > 8 and abelian = 1 then return; fi;
  els := Concatenation([One(G)], Difference(Elements(G), [One(G)]));
  pos := x -> Position(els,x)-1;
  mons := List(els, x -> List(els, y -> pos(x*y)));
  gens := List(GeneratorsOfGroup(G), pos);
  autos := List(Elements(AutomorphismGroup(G)), a -> List(els,x -> pos(Image(a,x))));
  path := Concatenation("group-", String(n), "-", String(id), ".txt");
  out := OutputTextFile(path, false);
  SetPrintFormattingStatus(out, false);
  PrintTo(out, n, " ", id, " ", Length(gens), " ", Length(autos), " ",
    abelian, "\n", gens, "\n", mons, "\n", autos, "\n");
  CloseStream(out);
  Print(n,"\t",id,"\t",abelian,"\t",Length(autos),"\n");
end;;
if not IsBound(GroupScanLimit) then GroupScanLimit := 32; fi;;
for n in [1..GroupScanLimit] do
  for id in [1..NumberSmallGroups(n)] do WriteGroup(n,id); od;
od;
Print("Complete.\n");
QUIT;
