/*@

  predicate CellInv (Cell c; int v) =
    c.data |-> v;

@*/

class Cell
{
    public int data;

    public Cell (int n)
    //@ requires true;
    //@ ensures  CellInv(this, n);
    {
        data = n;
    }

    public Cell clone ()
    //@ requires CellInv(this, ?v);
    //@ ensures  CellInv(this, v) &*& CellInv(result, v);
    {
        return new Cell(this.data);
    }
}

/*@

  predicate CounterInv (Counter c; int v) =
    c.incs |-> ?i &*&
    c.decs |-> ?d &*&
    CellInv(i, ?v1) &*&
    CellInv(d, ?v2) &*&
    v == v1 - v2;

@*/

/*@

lemma void store_take_drop<t>(list<t> xs, int index, t v)
  requires 0 <= index && index < length(xs);
  ensures store(xs, index, v) == append(take(index, xs), cons(v, drop(index + 1, xs)));
{
  switch(xs) {
    case nil:
    case cons(h, t):
      if(index == 0) {
      } else {
        store_take_drop(t, index - 1, v);
      }
  }
}

  @*/

class Counter
{
    Cell incs;
    Cell decs;

    public Counter ()
    //@ requires true;
    //@ ensures  CounterInv(this, 0);
    {
        incs = new Cell(0);
        decs = new Cell(0);
    }

    public Counter (Counter other)
    //@ requires CounterInv(other, ?v);
    //@ ensures  CounterInv(other, v) &*& CounterInv(this, v);
    {
        //@ open CounterInv(other, v);
        //@ open CellInv(other.incs, _);
        this.incs = other.incs.clone();

        //@ open CellInv(other.decs, _);
        this.decs = other.decs.clone();
    }

    public int getValue()
    //@ requires CounterInv(this, ?v);
    //@ ensures  result == v &*& CounterInv(this, v);
    {
      return incs.data - decs.data;
    }

    public void inc()
    //@ requires CounterInv(this, ?v);
    //@ ensures  CounterInv(this, v+1);
    {
        incs.data = incs.data + 1;
    }

    public void dec()
    //@ requires CounterInv(this, ?v);
    //@ ensures  CounterInv(this, v-1);
    {
        decs.data = decs.data + 1;
    }

    public static int get (int[] a, int i)
    //@ requires 0 <= i &*& i < a.length &*& array_slice(a, 0, a.length, ?vs);
    //@ ensures  result == nth(i, vs) &*& array_slice(a, 0, a.length, vs);
    {
        return a[i];
    }

    public static void set (int[] a, int i, int v)
    //@ requires 0 <= i &*& i < a.length &*& array_slice(a, 0, a.length, ?vs);
    //@ ensures  array_slice(a, 0, a.length, store(vs, i, v));
    {
        a[i] = v;
        //@ store_take_drop(vs, i, v);
    }
}
