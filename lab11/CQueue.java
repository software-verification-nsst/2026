import java.util.concurrent.locks.*;

/*@

  predicate Cell (Cell c; Cell nxt, int v) =
    c.next |-> nxt &*& c.content |-> v;

  predicate lseg (Cell from, Cell to; list <int> l) =
    from == to ?
      l == nil :
      from != null &*& from.content |-> ?v &*&
      from.next |-> ?next &*& lseg(next, to, ?nvs) &*&
      l == cons (v, nvs);

  predicate QueueInv (Queue q; list<int> vs) =
    q.first |-> ?first &*& q.last |-> ?last &*& q.length |-> ?ll &*&
    last == null ?
      first == null &*& vs == nil &*& ll == 0:
      lseg(last, null, cons(?v, nil)) &*& lseg(first, last, ?vs1) &*&
      vs == append(vs1, cons(v, nil)) &*& ll == length(vs);

  lemma void cell_null_lseg (Cell c)
    requires Cell(c, null, ?v); //??? &*& c != null
    ensures lseg(c, null, cons(v, nil));
  {
    open Cell(c, null, v);
  }

  lemma void lseg_null_cell (Cell c)
    requires lseg(c, null, cons(?v, nil));
    ensures Cell(c, null, v); //??? &*& c != null
  {
    open lseg(c, null, cons(v, nil));
    open lseg(c.next, null, nil);
  }

  @*/

/*@

  lemma void lseg_merge (Cell x, Cell y, Cell w)
    requires lseg(x, y, ?vs1) &*& lseg(y, w, ?vs2) &*& lseg(w, null, ?vs3);
    ensures lseg(x, w, append(vs1, vs2)) &*& lseg(w, null, vs3);
  {
    open lseg(w, null, vs3);
    open lseg(x, y, vs1);
    if (x != y) {
      lseg_merge(x.next, y, w);
    }
    else { }
  }

lemma_auto void length_one (list<int> vs, int x)
  requires true;
  ensures length(vs) + 1 == length(append(vs, cons(x, nil)));
{
  length_append(vs, cons(x, nil));
}
@*/

/*@

lemma void length_nil ()
  requires true;
  ensures length(nil) == 0;
{
}

lemma void length_diff (list<int> l1, list<int> l2)
  requires length(l1) != length(l2);
  ensures l1 != l2;
{
}

  @*/

class Cell
{
    Cell next;
    int content;

    public Cell (int v, Cell next)
    //@ requires true;
    //@ ensures Cell(this, next, v);
    {
        this.next = next;
        content = v;
    }

    public Cell clone()
    //@ requires Cell(this, ?n, ?v);
    //@ ensures Cell(this, n, v) &*& Cell(result, n, v);
    {
        Cell c = new Cell(this.content, this.next);
        return c;
    }
}

public class Queue
{
    Cell first;
    Cell last;
    int length;

    public Queue ()
    //@ requires true;
    //@ ensures QueueInv(this, nil);
    {
        first = null;
        last = null;
        length = 0;

        //@ close QueueInv(this, nil);
    }

    public void clear ()
    //@ requires QueueInv(this, ?l);
    //@ ensures QueueInv(this, nil);
    {
        //@ open QueueInv(this, l);
        first = null;
        last = null;
        length = 0;
        //@close QueueInv(this, nil);
    }

    public void add (int x)
    //@ requires QueueInv(this, ?l);
    //@ ensures QueueInv(this, append(l, cons(x, nil)));
    {
        Cell cell = new Cell(x, null);

        //@ open QueueInv(this, l);

        if (last == null) {
            last = cell;
            first = cell;
            length = 1;

            //@ cell_null_lseg(cell);
            //@ close QueueInv(this, cons(x, nil));
        }
        else {
            if (last == first) {
                //@ open lseg(first, last, ?vs1);

                //@ Cell old_last = last;
                last.next = cell;
                last = cell;
                //@ open Cell(last, null, x);

                length = 2;

                //@ close lseg(cell, null, cons(x, nil));
                //@ close QueueInv(this, append(l, cons(x, nil)));
            }
            else {
                //@ Cell old_last = last;
                last.next = cell;
                last = cell;

                //@ close Cell(last, null, x);

                length = length + 1;

                //@ cell_null_lseg(last);
                //@ lseg_merge(first, old_last, cell);
                //@ close QueueInv(this, _);
            }
        }
    }

    public boolean isEmpty ()
    //@ requires QueueInv(this, ?l);
    //@ ensures QueueInv(this, l) &*& result == (l == nil);
    {
        return length == 0;
    }

    public int take ()
    //@ requires QueueInv(this, cons(?v, ?vs));
    //@ ensures QueueInv(this, vs) &*& result == v;
    {
        //@ open QueueInv(this, cons(v, vs));
        //@ open lseg(first, last, ?vv);

        if (first == last) {
            int c = first.content;
            this.clear();

            return c;
        }
        else {
            int c = first.content;
            length = length - 1;
            first = first.next;

            return c;
        }
    }

    public void transfer (Queue other)
    //@ requires QueueInv(this, ?l1) &*& QueueInv(other, ?l2);
    //@ ensures QueueInv(this, append(l1, l2)) &*& QueueInv(other, nil);
    {
        if (other.length > 0) {
            while (!other.isEmpty())
            /*@ invariant QueueInv(this, ?lthis) &*& QueueInv(other, ?lother)
                      &*& append(l1, l2) == append(lthis, lother); @*/
            {
                //@ open QueueInv(other, cons(?x, ?vs));

                int v = other.take();
                this.add(v);

                //@ append_assoc(lthis, cons(x, nil), vs);
                //@ close QueueInv(this, append(lthis, cons(x, nil)));
            }
        }
    }
}

class Client
{
    public static void transfer (Queue q1, Queue q2)
    //@ requires QueueInv(q1, ?l1) &*& QueueInv(q2, ?l2);
    //@ ensures QueueInv(q1, append(l1, l2)) &*& QueueInv(q2, nil);
    {
        if (q2.length > 0) {
            while (!q2.isEmpty())
            /*@ invariant QueueInv(q1, ?lthis) &*& QueueInv(q2, ?lother)
                      &*& append(l1, l2) == append(lthis, lother); @*/
            {
                //@ open QueueInv(q2, cons(?x, ?vs));
                //@ open QueueInv(q1, _);

                int v = q2.take();
                q1.add(v);

                //@ append_assoc(lthis, cons(x, nil), vs);
                //@ close QueueInv(q1, append(lthis, cons(x, nil)));
            }
        }
    }
}
