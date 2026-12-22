import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.semantic.ErrorCode;
import tla2sany.semantic.Errors;
import java.io.*;
import java.util.*;

/**
 * Reads file paths from stdin and prints "<path> <verdict>", where the verdict is `ok`, `syntax`,
 * or the sorted, comma-separated codes of the errors SANY reports. Levels are checked if the first
 * argument is `--levels`.
 */
public class SemV {
  static void collect(Errors e, Set<Integer> codes) {
    for (Errors.ErrorDetails d : e.getMessages())
      if (d.getCode().getSeverityLevel() == ErrorCode.ErrorLevel.ERROR) codes.add(d.getCode().getStandardValue());
  }

  public static void main(String[] a) throws Exception {
    BufferedReader r = new BufferedReader(new InputStreamReader(System.in));
    PrintStream sink = new PrintStream(new ByteArrayOutputStream());
    PrintStream out = System.out;
    String line;
    while ((line = r.readLine()) != null) {
      String file = line.trim();
      if (file.isEmpty()) continue;
      Set<Integer> codes = new TreeSet<>();
      String verdict = null;
      SpecObj spec = new SpecObj(file, null);
      try {
        SANY.frontEndInitialize();
        SANY.frontEndParse(spec, sink);
        if (spec.parseErrors.isSuccess()) SANY.frontEndSemanticAnalysis(spec, sink, a.length > 0 && a[0].equals("--levels"));
      } catch (Throwable t) {
        // errors are recorded in spec
      }
      collect(spec.parseErrors, codes);
      collect(spec.semanticErrors, codes);
      if (codes.isEmpty() && (spec.parseErrors.isFailure() || spec.semanticErrors.isFailure())) verdict = "syntax";
      if (verdict == null) verdict = codes.isEmpty() ? "ok" : codes.toString().replaceAll("[\\[\\] ]", "");
      out.println(file + " " + verdict);
    }
  }
}
